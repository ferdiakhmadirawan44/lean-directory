import FoundraSpendQuota
import LeanSVM.Verify.Footprint

open LeanSVM LeanSVM.Verify Foundra.SpendQuota

/-!
Bounty b-013 (foundra-spend-quota): a successful instruction changes no
memory byte outside the quota account's 72 data bytes.

Proof route: `WritesWithin` footprint algebra (`LeanSVM.Verify.Footprint`).
Both handlers write only via `pubkeyCopy` to `dataPtr + 8` (32 bytes) and
`writeDataU64` at offsets `0, 40, 48, 56, 64` (8 bytes each), all inside the
72-byte span; every other step is pure.  The quota account is the first
account (`Input.parse2` returns `Input.firstAccount input` first), and the
entrypoint never fails with exit code `0` (`ErrNZ`), so
`runEntry (entrypoint input) state = (0, result)` gives a successful run.
-/
private theorem writesWithin_writeDataU64 (quota : AccountView) (off v : UInt64)
    (hoff : off.toNat + 8 ≤ 72)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    WritesWithin (inSpan (AccountView.dataPtr quota) 72)
      (AccountView.writeDataU64 quota off v) := by
  have h72 : (72 : UInt64).toNat = 72 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have haddr : quota + (ABI.accDataOffset + off) = AccountView.dataPtr quota + off :=
    (UInt64.add_assoc quota ABI.accDataOffset off).symm
  have htoNat : (quota + (ABI.accDataOffset + off)).toNat + 8 ≤ 2 ^ 64 := by
    rw [haddr, u64_add_toNat_noWrap (by omega)]
    omega
  refine WritesWithin.weaken ?_ (WritesWithin.writeDataU64 quota off v htoNat)
  intro x hx
  unfold inSpan at hx ⊢
  rw [haddr, u64_add_toNat_noWrap (by omega)] at hx
  omega

/-- `reserve` never changes s0 on success. -/
private theorem pureM_reserve (budget perRequest reserved expected sequence amount : UInt64) :
    PureM (reserve budget perRequest reserved expected sequence amount) := by
  intro s a s' h
  obtain ⟨total, following⟩ := a
  exact (successfulReservation budget perRequest reserved expected sequence amount
    total following s s' h).2.2.2.2.2.2.2

/-- Handler level: `reserveQuota` writes only inside the quota's 72 data bytes.
    (In fact only offsets 56 and 64.) -/
theorem reserveQuota_writesWithin (quota authority : AccountView)
    (sequence amount : UInt64)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    WritesWithin (inSpan (AccountView.dataPtr quota) 72)
      (reserveQuota quota authority sequence amount) := by
  unfold reserveQuota
  refine WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.readDataU64 quota 0)) fun _ =>
    WritesWithin.bind (WritesWithin.require _ _ _) fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.requireKeyEq _ _ _)) fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.readDataU64 quota budgetOffset)) fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.readDataU64 quota perRequestOffset)) fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.readDataU64 quota reservedOffset)) fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.readDataU64 quota sequenceOffset)) fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _ (pureM_reserve _ _ _ _ sequence amount)) fun _ =>
    WritesWithin.bind (writesWithin_writeDataU64 quota reservedOffset _ (by decide) fits) fun _ =>
    writesWithin_writeDataU64 quota sequenceOffset _ (by decide) fits

/-- Handler level: `initializeQuota` writes only inside the quota's 72 data
    bytes.  (The stored authority key at offset 8, then offsets 40/48/56/64/0.) -/
theorem initializeQuota_writesWithin (quota authority : AccountView)
    (budget perRequest : UInt64)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    WritesWithin (inSpan (AccountView.dataPtr quota) 72)
      (initializeQuota quota authority budget perRequest) := by
  have h72 : (72 : UInt64).toNat = 72 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hauth : authorityOffset.toNat = 8 := rfl
  have hcopy : WritesWithin (inSpan (AccountView.dataPtr quota) 72)
      (pubkeyCopy (AccountView.dataPtr quota + authorityOffset)
        (AccountView.keyPtr authority)) := by
    have hd : (AccountView.dataPtr quota + authorityOffset).toNat + 32 ≤ 2 ^ 64 := by
      rw [u64_add_toNat_noWrap (by
        show (AccountView.dataPtr quota).toNat + authorityOffset.toNat < 2 ^ 64
        omega)]
      omega
    refine WritesWithin.weaken ?_ (WritesWithin.pubkeyCopy _ _ hd)
    intro x hx
    unfold inSpan at hx ⊢
    rw [u64_add_toNat_noWrap (by
      show (AccountView.dataPtr quota).toNat + authorityOffset.toNat < 2 ^ 64
      omega)] at hx
    omega
  unfold initializeQuota
  refine WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.requireSigner quota _)) fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.readDataU64 quota 0)) fun _ =>
    WritesWithin.bind (WritesWithin.require _ _ _) fun _ =>
    WritesWithin.bind (WritesWithin.require _ _ _) fun _ =>
    WritesWithin.bind hcopy fun _ =>
    WritesWithin.bind (writesWithin_writeDataU64 quota budgetOffset _ (by decide) fits) fun _ =>
    WritesWithin.bind (writesWithin_writeDataU64 quota perRequestOffset _ (by decide) fits) fun _ =>
    WritesWithin.bind (writesWithin_writeDataU64 quota reservedOffset _ (by decide) fits) fun _ =>
    WritesWithin.bind (writesWithin_writeDataU64 quota sequenceOffset _ (by decide) fits) fun _ =>
    writesWithin_writeDataU64 quota 0 _ (by decide) fits

/-- Eliminate a successful entrypoint run: parsing, checks, and dispatch all
    happen in the unchanged pre-s0, and success means operation `1`
    (initialize) or `2` (reserve) succeeded from `s0`. -/
private theorem entrypoint_ok_elim (input : Ptr) (s0 s1 : SvmState)
    (h : entrypoint input s0 = .ok () s1) :
    ∃ quota authority ix programId,
      Input.parse2 input s0 = .ok (quota, authority, ix, programId) s0 ∧
      ((initializeQuota quota authority (s0.readU64 (ix.ptr + 8))
            (s0.readU64 (ix.ptr + 16)) s0 = .ok () s1) ∨
       (reserveQuota quota authority (s0.readU64 (ix.ptr + 8))
            (s0.readU64 (ix.ptr + 16)) s0 = .ok () s1)) := by
  unfold entrypoint at h
  simp only [bind_ok_iff] at h
  rcases h with ⟨count, s1, hcount, h⟩
  have hs1 : s1 = s0 := PureM.numAccounts input s0 count s1 hcount
  rw [hs1] at h
  rcases h with ⟨_, s2, hreq, h⟩
  have hs2 : s2 = s0 := ((require_ok_iff _ _ _ _ _).mp hreq).2
  rw [hs2] at h
  rcases h with ⟨⟨quota, authority, ix, programId⟩, s3, hparse, h⟩
  have hs3 : s3 = s0 := PureM.parse2 input s0 _ s3 hparse
  rw [hs3] at h
  rcases h with ⟨_, s4, hreq, h⟩
  have hs4 : s4 = s0 := ((require_ok_iff _ _ _ _ _).mp hreq).2
  rw [hs4] at h
  rcases h with ⟨_, s5, hstep, h⟩
  have hs5 : s5 = s0 := PureM.requireNonDup quota _ s0 () s5 hstep
  rw [hs5] at h
  rcases h with ⟨_, s6, hstep, h⟩
  have hs6 : s6 = s0 := PureM.requireNonDup authority _ s0 () s6 hstep
  rw [hs6] at h
  rcases h with ⟨_, s7, hstep, h⟩
  have hs7 : s7 = s0 := PureM.requireWritable quota _ s0 () s7 hstep
  rw [hs7] at h
  rcases h with ⟨_, s8, hstep, h⟩
  have hs8 : s8 = s0 := PureM.requireSigner authority _ s0 () s8 hstep
  rw [hs8] at h
  rcases h with ⟨_, s9, hstep, h⟩
  have hs9 : s9 = s0 := PureM.requireKeyEq _ _ _ s0 () s9 hstep
  rw [hs9] at h
  rcases h with ⟨size, s10, hstep, h⟩
  have hs10 : s10 = s0 := PureM.dataLen quota s0 size s10 hstep
  rw [hs10] at h
  rcases h with ⟨_, s11, hreq, h⟩
  have hs11 : s11 = s0 := ((require_ok_iff _ _ _ _ _).mp hreq).2
  rw [hs11] at h
  rcases h with ⟨operation, s12, hstep, h⟩
  obtain ⟨hopval, hs12⟩ := (loadU64_ok_iff ix.ptr 0 operation s0 s12).mp hstep
  rw [hs12] at h
  subst hopval
  rcases h with ⟨first, s13, hstep, h⟩
  obtain ⟨hfirst, hs13⟩ := (loadU64_ok_iff ix.ptr 8 first s0 s13).mp hstep
  rw [hs13] at h
  subst hfirst
  rcases h with ⟨second, s14, hstep, h⟩
  obtain ⟨hsecond, hs14⟩ := (loadU64_ok_iff ix.ptr 16 second s0 s14).mp hstep
  rw [hs14] at h
  subst hsecond
  rw [hs3] at hparse
  refine ⟨quota, authority, ix, programId, hparse, ?_⟩
  by_cases hop1 : s0.readU64 (ix.ptr + 0) = 1
  · left
    simp only [hop1, beq_self_eq_true, ↓reduceIte] at h
    exact h
  · by_cases hop2 : s0.readU64 (ix.ptr + 0) = 2
    · right
      have hne : ¬ (s0.readU64 (ix.ptr + 0) == 1) = true := by
        simp only [beq_iff_eq]
        exact hop1
      simp only [hop2, beq_self_eq_true, ↓reduceIte] at h
      exact h
    · exfalso
      have hne1 : ¬ (s0.readU64 (ix.ptr + 0) == 1) = true := by
        simp only [beq_iff_eq]
        exact hop1
      have hne2 : ¬ (s0.readU64 (ix.ptr + 0) == 2) = true := by
        simp only [beq_iff_eq]
        exact hop2
      simp only [hne1, hne2] at h
      cases h

theorem parse2_fst (input : Ptr) (s s' : SvmState)
    (quota authority : AccountView) (ix : ByteSlice) (programId : Ptr)
    (h : Input.parse2 input s = .ok (quota, authority, ix, programId) s') :
    quota = Input.firstAccount input := by
  unfold Input.parse2 at h
  simp only [bind_ok_iff] at h
  rcases h with ⟨n, s1, _, h⟩
  rcases h with ⟨_, s2, _, h⟩
  rcases h with ⟨acc1, s3, _, h⟩
  rcases h with ⟨after1, s4, _, h⟩
  rcases h with ⟨after, s5, _, h⟩
  rcases h with ⟨ixLen, s6, _, h⟩
  cases h
  rfl

/-- `ErrNZ m`: `m` never fails with exit code `0`, so `runEntry m s = (0, s')`
    implies `m s = .ok () s'`. -/
private def ErrNZ {α : Type} (m : SolanaM α) : Prop :=
  ∀ s code s', m s = .err code s' → code ≠ 0

namespace ErrNZ

theorem bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : ErrNZ m) (hf : ∀ a, ErrNZ (f a)) : ErrNZ (m >>= f) := by
  intro s code s' h
  change SolanaM.bind m f s = .err code s' at h
  unfold SolanaM.bind at h
  cases hm_eq : m s with
  | err c st =>
    rw [hm_eq] at h
    cases h
    exact hm s code s' hm_eq
  | ok a s1 =>
    rw [hm_eq] at h
    exact hf a s1 code s' h

theorem pure {α : Type} (a : α) : ErrNZ (Pure.pure a : SolanaM α) := by
  intro s code s' h
  cases h

theorem fail {α : Type} {code : UInt64} (hc : code ≠ 0) :
    ErrNZ (SolanaM.fail code : SolanaM α) := by
  intro s c s' h
  unfold SolanaM.fail at h
  cases h
  exact hc

theorem require {cond : Bool} {code : UInt64} (hc : code ≠ 0) :
    ErrNZ (SolanaM.require cond code) := by
  intro s c s' h
  unfold SolanaM.require at h
  cases cond with
  | true => cases h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h
    cases h
    exact hc

theorem ite {α : Type} (c : Prop) [Decidable c] {t e : SolanaM α}
    (ht : c → ErrNZ t) (he : ¬ c → ErrNZ e) : ErrNZ (if c then t else e) := by
  intro s code s' h
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h; exact ht hc s code s' h
  · simp only [hc, ↓reduceIte] at h; exact he hc s code s' h

theorem cond {α : Type} (b : Bool) {t e : SolanaM α}
    (ht : b = true → ErrNZ t) (he : b = false → ErrNZ e) :
    ErrNZ (if b then t else e) :=
  ite (b = true) ht (fun h => he (Bool.eq_false_iff.mpr h))

theorem rawLoadU8 (ptr : Ptr) : ErrNZ (LeanSVM.rawLoadU8 ptr) := by
  intro s code s' h; cases h

theorem rawLoadU64 (ptr : Ptr) : ErrNZ (LeanSVM.rawLoadU64 ptr) := by
  intro s code s' h; cases h

theorem rawStoreU64 (ptr v : UInt64) : ErrNZ (LeanSVM.rawStoreU64 ptr v) := by
  intro s code s' h; cases h

theorem loadU64 (ptr : Ptr) (off : UInt64 := 0) : ErrNZ (LeanSVM.loadU64 ptr off) :=
  rawLoadU64 (ptr + off)

theorem readDataU64 (acc : AccountView) (off : UInt64) :
    ErrNZ (AccountView.readDataU64 acc off) :=
  rawLoadU64 _

theorem writeDataU64 (acc : AccountView) (off v : UInt64) :
    ErrNZ (AccountView.writeDataU64 acc off v) :=
  rawStoreU64 _ _

theorem dataLen (acc : AccountView) : ErrNZ (AccountView.dataLen acc) :=
  rawLoadU64 _

theorem numAccounts (input : Ptr) : ErrNZ (Input.numAccounts input) :=
  rawLoadU64 input

theorem pubkeyEq (p1 p2 : Ptr) : ErrNZ (LeanSVM.pubkeyEq p1 p2) := by
  unfold LeanSVM.pubkeyEq
  refine bind (rawLoadU64 _) fun _ => bind (rawLoadU64 _) fun _ =>
    cond _ (fun _ => pure _) fun _ =>
    bind (rawLoadU64 _) fun _ => bind (rawLoadU64 _) fun _ =>
    cond _ (fun _ => pure _) fun _ =>
    bind (rawLoadU64 _) fun _ => bind (rawLoadU64 _) fun _ =>
    cond _ (fun _ => pure _) fun _ =>
    bind (rawLoadU64 _) fun _ => bind (rawLoadU64 _) fun _ => pure _

theorem requireKeyEq (p1 p2 : Ptr) {err : UInt64} (herr : err ≠ 0) :
    ErrNZ (LeanSVM.requireKeyEq p1 p2 err) :=
  bind (pubkeyEq p1 p2) (fun _ => require herr)

theorem isSigner (acc : AccountView) : ErrNZ (AccountView.isSigner acc) :=
  bind (rawLoadU8 _) (fun _ => pure _)

theorem isWritable (acc : AccountView) : ErrNZ (AccountView.isWritable acc) :=
  bind (rawLoadU8 _) (fun _ => pure _)

theorem requireSigner (acc : AccountView) {err : UInt64} (herr : err ≠ 0) :
    ErrNZ (AccountView.requireSigner acc err) :=
  bind (isSigner acc) (fun _ => require herr)

theorem requireWritable (acc : AccountView) {err : UInt64} (herr : err ≠ 0) :
    ErrNZ (AccountView.requireWritable acc err) :=
  bind (isWritable acc) (fun _ => require herr)

theorem requireNonDup (acc : AccountView) {err : UInt64} (herr : err ≠ 0) :
    ErrNZ (AccountView.requireNonDup acc err) :=
  bind (rawLoadU8 _) (fun _ => require herr)

theorem nextCursor (acc : AccountView) : ErrNZ (AccountView.nextCursor acc) :=
  bind (rawLoadU8 _) fun _ =>
    cond _ (fun _ => bind (rawLoadU64 _) fun _ => pure _) (fun _ => pure _)

theorem skipAccounts (cursor : Ptr) (rem : UInt64) :
    ErrNZ (Input.skipAccounts cursor rem) := by
  intro s code s' h
  suffices ∀ n : Nat, ∀ (r : UInt64) (c : Ptr), r.toNat = n →
      Input.skipAccounts c r s = .err code s' → code ≠ 0 from
    this rem.toNat rem cursor rfl h
  intro n
  induction n with
  | zero =>
    intro r c hr hok
    have hr0 : r = 0 := UInt64.toNat_inj.mp hr
    rw [hr0] at hok
    unfold Input.skipAccounts at hok
    simp only [↓reduceDIte, Pure.pure, SolanaM.pure] at hok
    cases hok
  | succ k ih =>
    intro r c hr hok
    have hne : r ≠ 0 := fun h0 => by subst h0; simp at hr
    unfold Input.skipAccounts at hok
    simp only [hne, ↓reduceDIte, Bind.bind, SolanaM.bind] at hok
    cases hnc : AccountView.nextCursor c s with
    | err e st =>
      rw [hnc] at hok
      cases hok
      exact nextCursor c s code s' hnc
    | ok nxt s1 =>
      rw [hnc] at hok
      have hs1 : s1 = s := PureM.nextCursor c s nxt s1 hnc
      rw [hs1] at hok
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hrsub : (r - 1).toNat = k := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]; omega
      exact ih (r - 1) nxt hrsub hok

theorem parse2 (input : Ptr) : ErrNZ (Input.parse2 input) :=
  bind (numAccounts input) fun _ =>
  bind (require (by decide : Err.notEnoughAccountKeys ≠ 0)) fun _ =>
  bind (nextCursor _) fun _ => bind (nextCursor _) fun _ =>
  bind (skipAccounts _ _) fun _ => bind (rawLoadU64 _) fun _ => pure _

theorem pubkeyCopy (dst src : Ptr) : ErrNZ (LeanSVM.pubkeyCopy dst src) := by
  unfold LeanSVM.pubkeyCopy
  refine bind (rawLoadU64 _) fun _ => bind (rawStoreU64 _ _) fun _ =>
    bind (rawLoadU64 _) fun _ => bind (rawStoreU64 _ _) fun _ =>
    bind (rawLoadU64 _) fun _ => bind (rawStoreU64 _ _) fun _ =>
    bind (rawLoadU64 _) fun _ => rawStoreU64 _ _

end ErrNZ

private theorem errNZ_reserve (budget perRequest reserved expected sequence amount : UInt64) :
    ErrNZ (reserve budget perRequest reserved expected sequence amount) := by
  unfold reserve
  refine ErrNZ.ite _ (fun _ => ErrNZ.fail (by decide)) fun _ =>
    ErrNZ.ite _ (fun _ => ErrNZ.fail (by decide)) fun _ =>
    ErrNZ.ite _ (fun _ => ErrNZ.fail (by decide)) fun _ =>
    ErrNZ.ite _ (fun _ => ErrNZ.fail (by decide)) fun _ =>
    ErrNZ.pure _

private theorem errNZ_initializeQuota (quota authority : AccountView)
    (budget perRequest : UInt64) :
    ErrNZ (initializeQuota quota authority budget perRequest) := by
  unfold initializeQuota
  refine ErrNZ.bind (ErrNZ.requireSigner quota (by decide)) fun _ =>
    ErrNZ.bind (ErrNZ.readDataU64 quota 0) fun _ =>
    ErrNZ.bind (ErrNZ.require (by decide)) fun _ =>
    ErrNZ.bind (ErrNZ.require (by decide)) fun _ =>
    ErrNZ.bind (ErrNZ.pubkeyCopy _ _) fun _ =>
    ErrNZ.bind (ErrNZ.writeDataU64 quota budgetOffset budget) fun _ =>
    ErrNZ.bind (ErrNZ.writeDataU64 quota perRequestOffset perRequest) fun _ =>
    ErrNZ.bind (ErrNZ.writeDataU64 quota reservedOffset 0) fun _ =>
    ErrNZ.bind (ErrNZ.writeDataU64 quota sequenceOffset 1) fun _ =>
    ErrNZ.writeDataU64 quota 0 1

private theorem errNZ_reserveQuota (quota authority : AccountView)
    (sequence amount : UInt64) :
    ErrNZ (reserveQuota quota authority sequence amount) := by
  unfold reserveQuota
  refine ErrNZ.bind (ErrNZ.readDataU64 quota 0) fun _ =>
    ErrNZ.bind (ErrNZ.require (by decide)) fun _ =>
    ErrNZ.bind (ErrNZ.requireKeyEq _ _ (by decide)) fun _ =>
    ErrNZ.bind (ErrNZ.readDataU64 quota budgetOffset) fun _ =>
    ErrNZ.bind (ErrNZ.readDataU64 quota perRequestOffset) fun _ =>
    ErrNZ.bind (ErrNZ.readDataU64 quota reservedOffset) fun _ =>
    ErrNZ.bind (ErrNZ.readDataU64 quota sequenceOffset) fun _ =>
    ErrNZ.bind (errNZ_reserve _ _ _ _ sequence amount) fun _ =>
    ErrNZ.bind (ErrNZ.writeDataU64 quota reservedOffset _) fun _ =>
    ErrNZ.writeDataU64 quota sequenceOffset _

private theorem errNZ_entrypoint (input : Ptr) : ErrNZ (entrypoint input) := by
  unfold entrypoint
  refine ErrNZ.bind (ErrNZ.numAccounts input) fun _ =>
    ErrNZ.bind (ErrNZ.require (by decide)) fun _ =>
    ErrNZ.bind (ErrNZ.parse2 input) fun ⟨quota, authority, ix, programId⟩ =>
    ErrNZ.bind (ErrNZ.require (by decide)) fun _ =>
    ErrNZ.bind (ErrNZ.requireNonDup quota (by decide)) fun _ =>
    ErrNZ.bind (ErrNZ.requireNonDup authority (by decide)) fun _ =>
    ErrNZ.bind (ErrNZ.requireWritable quota (by decide)) fun _ =>
    ErrNZ.bind (ErrNZ.requireSigner authority (by decide)) fun _ =>
    ErrNZ.bind (ErrNZ.requireKeyEq _ _ (by decide)) fun _ =>
    ErrNZ.bind (ErrNZ.dataLen quota) fun _ =>
    ErrNZ.bind (ErrNZ.require (by decide)) fun _ =>
    ErrNZ.bind (ErrNZ.loadU64 ix.ptr 0) fun operation =>
    ErrNZ.bind (ErrNZ.loadU64 ix.ptr 8) fun first =>
    ErrNZ.bind (ErrNZ.loadU64 ix.ptr 16) fun second =>
    ErrNZ.cond _ (fun _ => errNZ_initializeQuota quota authority first second) fun _ =>
    ErrNZ.cond _ (fun _ => errNZ_reserveQuota quota authority first second) fun _ =>
    ErrNZ.fail (by decide)

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_writes_only_quota_data (input : Ptr) (state result : SvmState)
    (fits : (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ 2 ^ 64)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result))
    (addr : UInt64)
    (outside : addr.toNat < (AccountView.dataPtr (Input.firstAccount input)).toNat ∨
      (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ addr.toNat) :
    result.readU8 addr = state.readU8 addr := by
  cases h : entrypoint input state with
  | err code result' =>
    have hrun : SolanaM.runEntry (entrypoint input) state = (code, result') := by
      simp [SolanaM.runEntry, h]
    rw [accepted] at hrun
    cases hrun
    exact absurd rfl (errNZ_entrypoint input state 0 result h)
  | ok a result' =>
    cases a
    have hrun : SolanaM.runEntry (entrypoint input) state = (0, result') := by
      simp [SolanaM.runEntry, h]
    rw [accepted] at hrun
    cases hrun
    obtain ⟨quota, authority, ix, programId, hparse, hdispatch⟩ :=
      entrypoint_ok_elim input state result h
    have hquota : quota = Input.firstAccount input :=
      parse2_fst input state state quota authority ix programId hparse
    subst hquota
    have hmem : memEqOutside result.mem state.mem
        (inSpan (AccountView.dataPtr (Input.firstAccount input)) 72) := by
      rcases hdispatch with hinit | hreserve
      · exact initializeQuota_writesWithin _ authority _ _ fits state () result hinit
      · exact reserveQuota_writesWithin _ authority _ _ fits state () result hreserve
    have hnot : ¬ inSpan (AccountView.dataPtr (Input.firstAccount input)) 72 addr := by
      intro hin
      unfold inSpan at hin
      have h72 : (72 : UInt64).toNat = 72 := rfl
      rcases outside with hout | hout <;> omega
    exact hmem addr hnot
