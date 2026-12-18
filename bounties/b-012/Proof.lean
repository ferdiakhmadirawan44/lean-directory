import FoundraSpendQuota

open LeanSVM LeanSVM.Verify Foundra.SpendQuota

/-! Bounty b-012: a successful reserve was signed by the quota's stored
    authority.  Strategy: `runEntry = (0, result)` gives a successful
    entrypoint run (every entrypoint failure code is nonzero, via the
    `NoZeroErr` predicate below); eliminating that run shows the second
    account signed and dispatch reached `initializeQuota` or
    `reserveQuota` in the unchanged pre-state; the initialized version
    word `1` rules out `initializeQuota` (it requires version `0`), and a
    successful `reserveQuota` passed the stored-authority key check. -/

/-- A computation never fails with exit code `0`. -/
private def NoZeroErr {α : Type} (m : SolanaM α) : Prop :=
  ∀ (s : SvmState) (code : UInt64) (s' : SvmState), m s = .err code s' → code ≠ 0

namespace NoZeroErr

theorem pure {α : Type} (a : α) : NoZeroErr (Pure.pure a : SolanaM α) := by
  intro s code s' h; cases h

theorem solanaPure {α : Type} (a : α) : NoZeroErr (SolanaM.pure a) := by
  intro s code s' h; cases h

theorem fail {α : Type} {c : UInt64} (hc : c ≠ 0) :
    NoZeroErr (SolanaM.fail c : SolanaM α) := by
  intro s code s' h; cases h; exact hc

theorem require (cond : Bool) {c : UInt64} (hc : c ≠ 0) :
    NoZeroErr (SolanaM.require cond c) := by
  intro s code s' h
  unfold SolanaM.require at h
  cases cond <;> simp only [SolanaM.pure, SolanaM.fail, Bool.false_eq_true,
    ↓reduceIte] at h
  · cases h; exact hc
  · cases h

theorem bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : NoZeroErr m) (hf : ∀ a, NoZeroErr (f a)) : NoZeroErr (m >>= f) := by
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

theorem ite {α : Type} (c : Prop) [Decidable c] {t e : SolanaM α}
    (ht : c → NoZeroErr t) (he : ¬ c → NoZeroErr e) :
    NoZeroErr (if c then t else e) := by
  intro s code s' h
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h; exact ht hc s code s' h
  · simp only [hc, ↓reduceIte] at h; exact he hc s code s' h

theorem cond {α : Type} (b : Bool) {t e : SolanaM α}
    (ht : b = true → NoZeroErr t) (he : b = false → NoZeroErr e) :
    NoZeroErr (if b then t else e) :=
  ite (b = true) ht (fun h => he (Bool.eq_false_iff.mpr h))

theorem rawLoadU8 (ptr : Ptr) : NoZeroErr (LeanSVM.rawLoadU8 ptr) := by
  intro s code s' h; cases h

theorem rawLoadU64 (ptr : Ptr) : NoZeroErr (LeanSVM.rawLoadU64 ptr) := by
  intro s code s' h; cases h

theorem rawStoreU64 (ptr : Ptr) (v : UInt64) :
    NoZeroErr (LeanSVM.rawStoreU64 ptr v) := by
  intro s code s' h; cases h

theorem loadU64 (ptr : Ptr) (off : UInt64 := 0) :
    NoZeroErr (LeanSVM.loadU64 ptr off) :=
  rawLoadU64 (ptr + off)

theorem pubkeyEq (p1 p2 : Ptr) : NoZeroErr (LeanSVM.pubkeyEq p1 p2) := by
  unfold LeanSVM.pubkeyEq
  refine bind (rawLoadU64 _) fun _ => bind (rawLoadU64 _) fun _ =>
    cond _ (fun _ => pure _) fun _ =>
    bind (rawLoadU64 _) fun _ => bind (rawLoadU64 _) fun _ =>
    cond _ (fun _ => pure _) fun _ =>
    bind (rawLoadU64 _) fun _ => bind (rawLoadU64 _) fun _ =>
    cond _ (fun _ => pure _) fun _ =>
    bind (rawLoadU64 _) fun _ => bind (rawLoadU64 _) fun _ => pure _

theorem pubkeyCopy (dst src : Ptr) : NoZeroErr (LeanSVM.pubkeyCopy dst src) := by
  unfold LeanSVM.pubkeyCopy
  refine bind (rawLoadU64 _) fun w0 => bind (rawStoreU64 _ w0) fun _ =>
    bind (rawLoadU64 _) fun w1 => bind (rawStoreU64 _ w1) fun _ =>
    bind (rawLoadU64 _) fun w2 => bind (rawStoreU64 _ w2) fun _ =>
    bind (rawLoadU64 _) fun w3 => rawStoreU64 _ w3

theorem requireKeyEq (p1 p2 : Ptr) {err : UInt64} (herr : err ≠ 0) :
    NoZeroErr (LeanSVM.requireKeyEq p1 p2 err) :=
  bind (pubkeyEq p1 p2) (fun _ => require _ herr)

theorem isSigner (acc : AccountView) : NoZeroErr (AccountView.isSigner acc) :=
  bind (rawLoadU8 _) (fun _ => pure _)

theorem isWritable (acc : AccountView) : NoZeroErr (AccountView.isWritable acc) :=
  bind (rawLoadU8 _) (fun _ => pure _)

theorem requireSigner (acc : AccountView) {err : UInt64} (herr : err ≠ 0) :
    NoZeroErr (AccountView.requireSigner acc err) :=
  bind (isSigner acc) (fun _ => require _ herr)

theorem requireWritable (acc : AccountView) {err : UInt64} (herr : err ≠ 0) :
    NoZeroErr (AccountView.requireWritable acc err) :=
  bind (isWritable acc) (fun _ => require _ herr)

theorem requireNonDup (acc : AccountView) {err : UInt64} (herr : err ≠ 0) :
    NoZeroErr (AccountView.requireNonDup acc err) :=
  bind (rawLoadU8 _) (fun _ => require _ herr)

theorem nextCursor (acc : AccountView) : NoZeroErr (AccountView.nextCursor acc) :=
  bind (rawLoadU8 _) fun _ =>
    cond _ (fun _ => bind (rawLoadU64 _) fun _ => pure _) (fun _ => pure _)

theorem numAccounts (input : Ptr) : NoZeroErr (Input.numAccounts input) :=
  rawLoadU64 input

theorem skipAccounts (cursor : Ptr) (rem : UInt64) :
    NoZeroErr (Input.skipAccounts cursor rem) := by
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
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]
        omega
      exact ih (r - 1) nxt hrsub hok

theorem parse2 (input : Ptr) : NoZeroErr (Input.parse2 input) :=
  bind (numAccounts input) fun _ =>
    bind (require _ (by decide)) fun _ =>
    bind (nextCursor _) fun _ => bind (nextCursor _) fun _ =>
    bind (skipAccounts _ _) fun _ => bind (rawLoadU64 _) fun _ => pure _

theorem dataLen (acc : AccountView) : NoZeroErr (AccountView.dataLen acc) :=
  rawLoadU64 _

theorem readDataU64 (acc : AccountView) (off : UInt64) :
    NoZeroErr (AccountView.readDataU64 acc off) :=
  rawLoadU64 _

theorem writeDataU64 (acc : AccountView) (off v : UInt64) :
    NoZeroErr (AccountView.writeDataU64 acc off v) :=
  rawStoreU64 _ _

theorem reserve (budget perRequest reserved expected sequence amount : UInt64) :
    NoZeroErr (Foundra.SpendQuota.reserve budget perRequest reserved expected
      sequence amount) := by
  unfold Foundra.SpendQuota.reserve
  refine ite _ (fun _ => fail (by decide)) fun _ =>
    ite _ (fun _ => fail (by decide)) fun _ =>
    ite _ (fun _ => fail (by decide)) fun _ =>
    ite _ (fun _ => fail (by decide)) fun _ => solanaPure _

theorem initializeQuota (quota authority : AccountView)
    (budget perRequest : UInt64) :
    NoZeroErr (Foundra.SpendQuota.initializeQuota quota authority budget
      perRequest) := by
  unfold Foundra.SpendQuota.initializeQuota
  refine bind (requireSigner quota (by decide)) fun _ =>
    bind (readDataU64 quota 0) fun _version =>
    bind (require _ (by decide)) fun _ =>
    bind (require _ (by decide)) fun _ =>
    bind (pubkeyCopy _ _) fun _ =>
    bind (writeDataU64 quota _ _) fun _ =>
    bind (writeDataU64 quota _ _) fun _ =>
    bind (writeDataU64 quota _ _) fun _ =>
    bind (writeDataU64 quota _ _) fun _ =>
    writeDataU64 quota _ _

theorem reserveQuota (quota authority : AccountView)
    (sequence amount : UInt64) :
    NoZeroErr (Foundra.SpendQuota.reserveQuota quota authority sequence
      amount) := by
  unfold Foundra.SpendQuota.reserveQuota
  refine bind (readDataU64 quota 0) fun _version =>
    bind (require _ (by decide)) fun _ =>
    bind (requireKeyEq _ _ (by decide)) fun _ =>
    bind (readDataU64 quota _) fun _budget =>
    bind (readDataU64 quota _) fun _perRequest =>
    bind (readDataU64 quota _) fun _reserved =>
    bind (readDataU64 quota _) fun _expected =>
    bind (reserve _ _ _ _ _ _) fun _values =>
    bind (writeDataU64 quota _ _) fun _ =>
    writeDataU64 quota _ _

theorem entrypoint (input : Ptr) :
    NoZeroErr (Foundra.SpendQuota.entrypoint input) := by
  unfold Foundra.SpendQuota.entrypoint
  refine bind (numAccounts input) fun _count =>
    bind (require _ (by decide)) fun _ =>
    bind (parse2 input) fun ⟨quota, authority, ix, _programId⟩ =>
    bind (require _ (by decide)) fun _ =>
    bind (requireNonDup quota (by decide)) fun _ =>
    bind (requireNonDup authority (by decide)) fun _ =>
    bind (requireWritable quota (by decide)) fun _ =>
    bind (requireSigner authority (by decide)) fun _ =>
    bind (requireKeyEq _ _ (by decide)) fun _ =>
    bind (dataLen quota) fun _size =>
    bind (require _ (by decide)) fun _ =>
    bind (loadU64 ix.ptr 0) fun _operation =>
    bind (loadU64 ix.ptr 8) fun _first =>
    bind (loadU64 ix.ptr 16) fun _second =>
    cond _ (fun _ => initializeQuota quota authority _ _)
      (fun _ => cond _ (fun _ => reserveQuota quota authority _ _)
        (fun _ => fail (by decide)))

end NoZeroErr

/-- A successful `reserveQuota` passed the stored-authority key check, in
    the pre-state. -/
private theorem reserveQuota_storedAuthority (quota authority : AccountView)
    (sequence amount : UInt64) (s0 s1 : SvmState)
    (h : reserveQuota quota authority sequence amount s0 = .ok () s1) :
    readPubkey s0 (AccountView.dataPtr quota + authorityOffset) =
      readPubkey s0 (AccountView.keyPtr authority) := by
  unfold reserveQuota at h
  simp only [bind_ok_iff] at h
  rcases h with ⟨version, s1, hversion, h⟩
  have hs1 : s1 = s0 := PureM.readDataU64 quota 0 s0 version s1 hversion
  rw [hs1] at h
  rcases h with ⟨_, s2, hreq, h⟩
  have hs2 : s2 = s0 := ((require_ok_iff _ _ _ _ _).mp hreq).2
  rw [hs2] at h
  rcases h with ⟨_, s3, hkey, -⟩
  exact ((requireKeyEq_ok_iff _ _ _ _ _).mp hkey).1

/-- A successful `initializeQuota` read version `0` in the pre-state. -/
private theorem initializeQuota_version_zero (quota authority : AccountView)
    (budget perRequest : UInt64) (s0 s1 : SvmState)
    (h : initializeQuota quota authority budget perRequest s0 = .ok () s1) :
    s0.readU64 (AccountView.dataPtr quota) = 0 := by
  unfold initializeQuota at h
  simp only [bind_ok_iff] at h
  rcases h with ⟨_, s1, hsigner, h⟩
  have hs1 : s1 = s0 :=
    PureM.requireSigner quota _ s0 () s1 hsigner
  rw [hs1] at h
  rcases h with ⟨version, s2, hversion, h⟩
  have hs2 : s2 = s0 := PureM.readDataU64 quota 0 s0 version s2 hversion
  rw [hs2] at h
  rcases h with ⟨_, s3, hreq, -⟩
  have hcond : (version == 0) = true := ((require_ok_iff _ _ _ _ _).mp hreq).1
  have hversion0 : version = 0 := by
    simpa only [beq_iff_eq] using hcond
  have hread : version = s0.readU64 (quota + (ABI.accDataOffset + 0)) :=
    ((rawLoadU64_ok_iff _ _ _ _).mp hversion).1
  rw [hversion0] at hread
  have hptr : quota + (ABI.accDataOffset + 0) = AccountView.dataPtr quota := by
    simp [AccountView.dataPtr]
  rw [hptr] at hread
  exact hread.symm

/-- Eliminate a successful entrypoint run: parsing, the authority
    signature check, and dispatch all happen in the unchanged pre-state,
    and success means operation `1` (initialize) or `2` (reserve)
    succeeded from the pre-state. -/
private theorem entrypoint_ok_elim (input : Ptr) (s0 s1 : SvmState)
    (h : entrypoint input s0 = .ok () s1) :
    ∃ quota authority ix programId,
      Input.parse2 input s0 = .ok (quota, authority, ix, programId) s0 ∧
      s0.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
      ((s0.readU64 (ix.ptr + 0) = 1 ∧
          initializeQuota quota authority (s0.readU64 (ix.ptr + 8))
            (s0.readU64 (ix.ptr + 16)) s0 = .ok () s1) ∨
       (s0.readU64 (ix.ptr + 0) = 2 ∧
          reserveQuota quota authority (s0.readU64 (ix.ptr + 8))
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
  rcases h with ⟨_, s8, hsigner, h⟩
  have hs8 : s8 = s0 := PureM.requireSigner authority _ s0 () s8 hsigner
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
  rw [hs8] at hsigner
  refine ⟨quota, authority, ix, programId, hparse, ?_, ?_⟩
  · exact ((requireSigner_ok_iff authority _ s0 s0).mp hsigner).1
  · by_cases hop1 : s0.readU64 (ix.ptr + 0) = 1
    · left
      refine ⟨hop1, ?_⟩
      simp only [hop1, beq_self_eq_true, ↓reduceIte] at h
      exact h
    · by_cases hop2 : s0.readU64 (ix.ptr + 0) = 2
      · right
        refine ⟨hop2, ?_⟩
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

/-- `parse2` returns the first account and the cursor right after it. -/
private theorem parse2_components (input : Ptr) (s0 : SvmState)
    (quota authority : AccountView) (ix : ByteSlice) (programId : Ptr)
    (h : Input.parse2 input s0 = .ok (quota, authority, ix, programId) s0) :
    quota = Input.firstAccount input ∧
      AccountView.nextCursor quota s0 = .ok authority s0 := by
  unfold Input.parse2 at h
  simp only [bind_ok_iff] at h
  rcases h with ⟨n, s1, hn, h⟩
  have hs1 : s1 = s0 := PureM.numAccounts input s0 n s1 hn
  rw [hs1] at h
  rcases h with ⟨_, s2, hreq, h⟩
  have hs2 : s2 = s0 := ((require_ok_iff _ _ _ _ _).mp hreq).2
  rw [hs2] at h
  rcases h with ⟨acc1, s3, hnext, h⟩
  have hs3 : s3 = s0 :=
    PureM.nextCursor (Input.firstAccount input) s0 acc1 s3 hnext
  rw [hs3] at h
  rcases h with ⟨after1, s4, hafter, h⟩
  have hs4 : s4 = s0 := PureM.nextCursor acc1 s0 after1 s4 hafter
  rw [hs4] at h
  rcases h with ⟨after, s5, hskip, h⟩
  have hs5 : s5 = s0 := PureM.skipAccounts after1 (n - 2) s0 after s5 hskip
  rw [hs5] at h
  rcases h with ⟨ixLen, s6, hlen, h⟩
  have hs6 : s6 = s0 := PureM.rawLoadU64 after s0 ixLen s6 hlen
  rw [hs6] at h
  cases h
  rw [hs3] at hnext
  exact ⟨rfl, hnext⟩

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_reserve_signed_by_stored_authority (input authority : Ptr)
    (state result : SvmState)
    (second : AccountView.nextCursor (Input.firstAccount input) state = .ok authority state)
    (initialized : state.readU64 (AccountView.dataPtr (Input.firstAccount input)) = 1)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result)) :
    state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey state (AccountView.dataPtr (Input.firstAccount input) + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority) := by
  have hok : entrypoint input state = .ok () result := by
    cases hentry : entrypoint input state with
    | ok u s' =>
      cases u
      unfold SolanaM.runEntry at accepted
      rw [hentry] at accepted
      cases accepted
      simp
    | err code s' =>
      exfalso
      unfold SolanaM.runEntry at accepted
      rw [hentry] at accepted
      have hcode : code = 0 := congrArg Prod.fst accepted
      exact NoZeroErr.entrypoint input state code s' hentry hcode
  obtain ⟨quota, authority', ix, programId, hparse, hsigner, hdispatch⟩ :=
    entrypoint_ok_elim input state result hok
  obtain ⟨hquota, hnext⟩ :=
    parse2_components input state quota authority' ix programId hparse
  subst hquota
  have hauthority : authority' = authority := by
    rw [second] at hnext
    cases hnext
    rfl
  subst hauthority
  rcases hdispatch with ⟨-, hinit⟩ | ⟨-, hreserve⟩
  · exfalso
    have hzero := initializeQuota_version_zero _ _ _ _ state result hinit
    rw [initialized] at hzero
    exact absurd hzero (by decide)
  · exact ⟨hsigner,
      reserveQuota_storedAuthority _ _ _ _ state result hreserve⟩
