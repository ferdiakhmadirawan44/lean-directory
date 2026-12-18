import LeanMultisig.Model.StateMachine

open LeanMultisig.Model

theorem LeanMultisig.Model.spendingLimitUse_total_within_period (sl sl' : SpendingLimit)
    (uses : List (Nat × Nat))
    (h : uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl')
    (hsame : sl'.lastReset = sl.lastReset) :
    (uses.map Prod.fst).sum ≤ sl.remainingAmount := by
  -- One step: either no reset happened (lastReset unchanged and the remaining
  -- amount drops by exactly the used amount), or a reset happened and
  -- lastReset strictly increased.
  have step : ∀ (s s' : SpendingLimit) (a now : Nat),
      spendingLimitUse s a now = .ok s' →
      s.lastReset ≤ s'.lastReset ∧
      ((s'.lastReset = s.lastReset ∧ a + s'.remainingAmount = s.remainingAmount) ∨
        s.lastReset < s'.lastReset) := by
    intro s s' a now hs
    unfold spendingLimitUse at hs
    dsimp only at hs
    by_cases hreset :
        (s.periodSeconds > 0 && now > s.lastReset &&
          now - s.lastReset > s.periodSeconds) = true
    · simp only [hreset, ↓reduceIte] at hs
      have hc : s.periodSeconds > 0 ∧ now > s.lastReset ∧
          now - s.lastReset > s.periodSeconds := by
        simpa [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hreset
      by_cases hgt : a > s.amount
      · simp [hgt] at hs
      · simp [hgt] at hs
        cases hs
        have hdiv : 0 < (now - s.lastReset) / s.periodSeconds :=
          Nat.div_pos (by omega) hc.1
        have hprod : 0 < ((now - s.lastReset) / s.periodSeconds) * s.periodSeconds :=
          Nat.mul_pos hdiv hc.1
        dsimp only
        exact ⟨by omega, Or.inr (by omega)⟩
    · simp only [hreset, Bool.false_eq_true, ↓reduceIte] at hs
      by_cases hgt : a > s.remainingAmount
      · simp [hgt] at hs
      · simp [hgt] at hs
        cases hs
        dsimp only
        exact ⟨Nat.le_refl _, Or.inl ⟨rfl, by omega⟩⟩
  -- Induction over the list of uses: lastReset never decreases, and either
  -- the total used is bounded by the initial remaining amount, or some reset
  -- made lastReset strictly increase.
  have key : ∀ (uses : List (Nat × Nat)) (sl sl' : SpendingLimit),
      uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl' →
      sl.lastReset ≤ sl'.lastReset ∧
      ((uses.map Prod.fst).sum ≤ sl.remainingAmount ∨
        sl.lastReset < sl'.lastReset) := by
    intro uses
    induction uses with
    | nil =>
      intro sl sl' h
      cases h
      exact ⟨Nat.le_refl _, Or.inl (by simp)⟩
    | cons u rest ih =>
      intro sl sl' h
      have hdecomp : ∃ s1, spendingLimitUse sl u.1 u.2 = .ok s1 ∧
          rest.foldlM (fun s u => spendingLimitUse s u.1 u.2) s1 = .ok sl' := by
        cases hstep : spendingLimitUse sl u.1 u.2 with
        | error e =>
          simp [List.foldlM_cons, hstep, Bind.bind, Except.bind] at h
        | ok s1 =>
          exact ⟨s1, rfl, by simpa [List.foldlM_cons, hstep, Bind.bind, Except.bind] using h⟩
      obtain ⟨s1, hstep, hrest⟩ := hdecomp
      obtain ⟨hmono1, hcase⟩ := step sl s1 u.1 u.2 hstep
      obtain ⟨hmono2, hrest'⟩ := ih s1 sl' hrest
      refine ⟨by omega, ?_⟩
      rcases hcase with ⟨hlast, hrem⟩ | hlt
      · rcases hrest' with hsum | hlt2
        · refine Or.inl ?_
          simp only [List.map_cons, List.sum_cons]
          omega
        · exact Or.inr (by omega)
      · exact Or.inr (by omega)
  obtain ⟨-, htotal⟩ := key uses sl sl' h
  rcases htotal with hsum | hlt
  · exact hsum
  · omega
