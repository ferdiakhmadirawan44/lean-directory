import Postbasis.Policy

open Postbasis.Policy

private theorem check_eq_zero_of_step_code (s : State) (a : Action) (f : Facts)
    (h : (step s a f).code = 0) : check s a f = 0 := by
  by_cases hc : check s a f = 0
  · exact hc
  · exfalso
    have hcode : (step s a f).code = check s a f := by simp [step, hc]
    rw [h] at hcode
    exact hc hcode.symm

private theorem amount_le_balance_of_success_op_one (s : State) (a : Action) (f : Facts)
    (h : (step s a f).code = 0) (hop : a.op = 1) : a.amount ≤ s.balance := by
  by_cases hle : a.amount ≤ s.balance
  · exact hle
  · exfalso
    have hgt : s.balance < a.amount := UInt64.not_le.mp hle
    have hc := check_eq_zero_of_step_code s a f h
    simp [check, checkAuthorized, hop, hgt] at hc
    split at hc <;> try split at hc <;> try split at hc <;> try split at hc <;> try split at hc <;> try split at hc <;> try split at hc <;> try split at hc <;> try split at hc <;> try split at hc <;> try split at hc
    all_goals exact absurd hc (by decide)

private theorem op_four_or_six_of_pending_success (t : State) (a : Action) (f : Facts)
    (hpending : t.pending = 1) (h : (step t a f).code = 0) :
    a.op = 4 ∨ a.op = 6 := by
  by_cases h6 : a.op = 6
  · exact Or.inr h6
  by_cases h4 : a.op = 4
  · exact Or.inl h4
  exfalso
  have hc := check_eq_zero_of_step_code t a f h
  simp [check, checkAuthorized, hpending, h4, h6] at hc
  split at hc <;> try split at hc <;> try split at hc <;> try split at hc <;> try split at hc <;> try split at hc <;> try split at hc <;> try split at hc <;> try split at hc <;> try split at hc <;> try split at hc
  all_goals exact absurd hc (by decide)

private theorem step_balance_accounted (s : State) (a : Action) (f : Facts) :
    (step s a f).state.balance.toNat +
        (if (step s a f).code = 0 ∧ a.op = 1 then a.amount.toNat else 0) =
      s.balance.toNat := by
  by_cases hcode : (step s a f).code = 0
  · have hc := check_eq_zero_of_step_code s a f hcode
    by_cases hop : a.op = 1
    · rw [ite_eq_left ⟨hcode, hop⟩]
      have hle := amount_le_balance_of_success_op_one s a f hcode hop
      have hbal : (step s a f).state.balance = s.balance - a.amount := by
        simp [step, hc, commit, hop]
      rw [hbal, UInt64.toNat_sub_of_le _ _ hle]
      have hleNat : a.amount.toNat ≤ s.balance.toNat :=
        UInt64.le_iff_toNat_le.mp hle
      omega
    · rw [ite_eq_right (fun h => hop h.2)]
      have hbal : (step s a f).state.balance = s.balance := by
        simp [step, hc, commit, hop]
      simp [hbal]
  · rw [ite_eq_right (fun h => hcode h.1)]
    have hc : check s a f ≠ 0 := fun hc0 => hcode (by simp [step, hc0, commit])
    have hstate : (step s a f).state = s := by simp [step, hc]
    simp [hstate]

private theorem fold_balance_accounted (tr : List (Action × Facts)) (s : State) (n : Nat) :
    let r := tr.foldl (fun (acc : State × Nat) af =>
      let res := step acc.1 af.1 af.2
      (res.state, acc.2 + (if res.code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0))) (s, n)
    r.1.balance.toNat + r.2 = s.balance.toNat + n := by
  induction tr generalizing s n with
  | nil => simp
  | cons af tr ih =>
    obtain ⟨a, f⟩ := af
    simp only [List.foldl_cons]
    have hstep := step_balance_accounted s a f
    have ih' := ih (step s a f).state
      (n + (if (step s a f).code = 0 ∧ a.op = 1 then a.amount.toNat else 0))
    dsimp only at ih' ⊢
    omega

theorem Postbasis.Policy.withdrawals_paused_and_balance_accounted (s : State)
    (tr : List (Action × Facts)) :
    let r := tr.foldl (fun (acc : State × Nat) af =>
      let res := step acc.1 af.1 af.2
      (res.state, acc.2 + (if res.code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0))) (s, 0)
    r.1.balance.toNat + r.2 = s.balance.toNat ∧
      ∀ (t : State) (a : Action) (f : Facts), t.pending = 1 → (step t a f).code = 0 →
        a.op = 4 ∨ a.op = 6 := by
  refine ⟨?_, ?_⟩
  · have h := fold_balance_accounted tr s 0
    simpa using h
  · intro t a f hpending hcode
    exact op_four_or_six_of_pending_success t a f hpending hcode
