import LeanMultisig.Model.Proofs

open LeanMultisig.Model in
theorem LeanMultisig.Model.approvedRun_threshold_distinct_voters
    (ms : Multisig) (multisigKey creator : Pubkey) (txIndex : Nat) (created : Int)
    (p0 p : Proposal) (votes : List (Bool × Pubkey × Int)) (ts : Int)
    (hcreate : proposalCreate ms multisigKey creator txIndex false created = .ok p0)
    (hrun : votes.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
        if v.1 then proposalApprove ms q v.2.1 v.2.2 else proposalReject ms q v.2.1 v.2.2)
        p0 = .ok p)
    (happ : p.status = .approved ts) :
    p.approved.Nodup ∧ (∀ k ∈ p.approved, ms.memberHasPermission k .vote = true) ∧
      ms.threshold ≤ p.approved.length := by
  -- Members of the approval list after one approve step.
  have approve_mem : ∀ (q q' : Proposal) (member : Pubkey) (now : Int),
      proposalApprove ms q member now = .ok q' →
      ∀ k ∈ q'.approved, k = member ∨ k ∈ q.approved := by
    intro q q' member now h k hk
    unfold proposalApprove at h
    split at h; · cases h
    split at h; · cases h
    cases hst : q.status with
    | active _ =>
        rw [hst] at h
        dsimp only at h
        split at h; · cases h
        split at h; · cases h
        cases h
        dsimp only at hk
        exact (LeanMultisig.Model.Proofs.mem_insertKeySorted member k q.approved).mp hk
    | _ => rw [hst] at h; cases h
  -- Members of the approval list after one reject step were already there.
  have reject_mem : ∀ (q q' : Proposal) (member : Pubkey) (now : Int),
      proposalReject ms q member now = .ok q' →
      ∀ k ∈ q'.approved, k ∈ q.approved := by
    intro q q' member now h k hk
    unfold proposalReject at h
    split at h; · cases h
    split at h; · cases h
    cases hst : q.status with
    | active _ =>
        rw [hst] at h
        dsimp only at h
        split at h; · cases h
        split at h; · cases h
        cases h
        dsimp only at hk
        exact LeanMultisig.Model.Proofs.mem_removeKey_imp member k q.approved hk
    | _ => rw [hst] at h; cases h
  -- A reject step never leaves the proposal approved.
  have reject_not_approved : ∀ (q q' : Proposal) (member : Pubkey) (now : Int),
      proposalReject ms q member now = .ok q' →
      ∀ t : Int, q'.status ≠ .approved t := by
    intro q q' member now h t hts
    unfold proposalReject at h
    split at h; · cases h
    split at h; · cases h
    cases hst : q.status with
    | active _ =>
        rw [hst] at h
        dsimp only at h
        split at h; · cases h
        split at h; · cases h
        cases h
        dsimp only at hts
        split at hts
        · cases hts
        · cases hts
    | _ => rw [hst] at h; cases h
  -- The invariant carried through the whole run of votes.
  have step_inv : ∀ (q q' : Proposal) (v : Bool × Pubkey × Int),
      (q.approved.Nodup ∧ q.rejected.Nodup ∧
        (∀ k, k ∈ q.approved → k ∉ q.rejected) ∧
        (∀ k ∈ q.approved, ms.memberHasPermission k .vote = true) ∧
        (∀ t : Int, q.status = .approved t → ms.threshold ≤ q.approved.length)) →
      (if v.1 then proposalApprove ms q v.2.1 v.2.2
       else proposalReject ms q v.2.1 v.2.2) = .ok q' →
      (q'.approved.Nodup ∧ q'.rejected.Nodup ∧
        (∀ k, k ∈ q'.approved → k ∉ q'.rejected) ∧
        (∀ k ∈ q'.approved, ms.memberHasPermission k .vote = true) ∧
        (∀ t : Int, q'.status = .approved t → ms.threshold ≤ q'.approved.length)) := by
    intro q q' v hq hstep
    obtain ⟨hndA, hndR, hdisj, hperm, -⟩ := hq
    obtain ⟨b, member, now⟩ := v
    cases b with
    | false =>
        have hstep' : proposalReject ms q member now = .ok q' := by
          simpa using hstep
        obtain ⟨h1, h2, h3⟩ :=
          LeanMultisig.Model.Proofs.proposalReject_preserves_disjoint_and_nodup
            ms q q' member now hndA hndR hdisj hstep'
        refine ⟨h1, h2, h3, ?_, ?_⟩
        · intro k hk
          exact hperm k (reject_mem q q' member now hstep' k hk)
        · intro t hts
          exact absurd hts (reject_not_approved q q' member now hstep' t)
    | true =>
        have hstep' : proposalApprove ms q member now = .ok q' := by
          simpa using hstep
        obtain ⟨h1, h2, h3⟩ :=
          LeanMultisig.Model.Proofs.proposalApprove_preserves_disjoint_and_nodup
            ms q q' member now hndA hndR hdisj hstep'
        refine ⟨h1, h2, h3, ?_, ?_⟩
        · intro k hk
          cases approve_mem q q' member now hstep' k hk with
          | inl hkm =>
              subst hkm
              exact (LeanMultisig.Model.Proofs.proposalApprove_requires_vote
                ms q q' k now hstep').2
          | inr hkq => exact hperm k hkq
        · intro t hts
          exact LeanMultisig.Model.Proofs.proposalApprove_approved_implies_threshold
            ms q q' member now t hstep' hts
  have fold_inv : ∀ (vs : List (Bool × Pubkey × Int)) (q p' : Proposal),
      (q.approved.Nodup ∧ q.rejected.Nodup ∧
        (∀ k, k ∈ q.approved → k ∉ q.rejected) ∧
        (∀ k ∈ q.approved, ms.memberHasPermission k .vote = true) ∧
        (∀ t : Int, q.status = .approved t → ms.threshold ≤ q.approved.length)) →
      vs.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
          if v.1 then proposalApprove ms q v.2.1 v.2.2
          else proposalReject ms q v.2.1 v.2.2) q = .ok p' →
      (p'.approved.Nodup ∧ p'.rejected.Nodup ∧
        (∀ k, k ∈ p'.approved → k ∉ p'.rejected) ∧
        (∀ k ∈ p'.approved, ms.memberHasPermission k .vote = true) ∧
        (∀ t : Int, p'.status = .approved t → ms.threshold ≤ p'.approved.length)) := by
    intro vs
    induction vs with
    | nil =>
        intro q p' hq hrun'
        simp only [List.foldlM] at hrun'
        cases hrun'
        exact hq
    | cons v vs ih =>
        intro q p' hq hrun'
        cases hstep : (if v.1 then proposalApprove ms q v.2.1 v.2.2
            else proposalReject ms q v.2.1 v.2.2) with
        | error e =>
            simp only [List.foldlM_cons, hstep] at hrun'
            cases hrun'
        | ok q' =>
            have hrun'' : vs.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
                if v.1 then proposalApprove ms q v.2.1 v.2.2
                else proposalReject ms q v.2.1 v.2.2) q' = .ok p' := by
                simp only [List.foldlM_cons, hstep] at hrun'
                exact hrun'
            exact ih q' p' (step_inv q q' v hq hstep) hrun''
  -- The freshly created (non-draft) proposal satisfies the invariant.
  have h0 : (p0.approved.Nodup ∧ p0.rejected.Nodup ∧
      (∀ k, k ∈ p0.approved → k ∉ p0.rejected) ∧
      (∀ k ∈ p0.approved, ms.memberHasPermission k .vote = true) ∧
      (∀ t : Int, p0.status = .approved t → ms.threshold ≤ p0.approved.length)) := by
    unfold proposalCreate at hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    cases hcreate
    refine ⟨by simp, by simp, by simp, by simp, ?_⟩
    intro t hts
    simp at hts
  obtain ⟨hnd, -, -, hperm, hthr⟩ := fold_inv votes p0 p h0 hrun
  exact ⟨hnd, hperm, hthr ts happ⟩
