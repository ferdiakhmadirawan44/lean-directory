import Geppetto

open LeanSVM
open LeanSVM.Verify

/-- Exact effect of a successful `close`. -/
private theorem close_state_exact (target recipient : LeanSVM.AccountView)
    (s s' : SvmState)
    (h : Geppetto.AccountView.close target recipient s = .ok () s') :
    s.readU8 (target + ABI.accIsWritableOffset) ≠ 0 ∧
    s.readU8 (recipient + ABI.accIsWritableOffset) ≠ 0 ∧
    readPubkey s (LeanSVM.AccountView.keyPtr target) ≠
      readPubkey s (LeanSVM.AccountView.keyPtr recipient) ∧
    (s.readU64 (recipient + ABI.accLamportsOffset)).toNat +
        (s.readU64 (target + ABI.accLamportsOffset)).toNat < 2 ^ 64 ∧
    s' =
      let s1 := (s.writeU64 (target + ABI.accLamportsOffset) 0).writeU64
        (recipient + ABI.accLamportsOffset)
        (s.readU64 (recipient + ABI.accLamportsOffset) +
          s.readU64 (target + ABI.accLamportsOffset))
      let s2 := if s1.readU64 (target + ABI.accDataLenOffset) ≥ 8 then
          s1.writeU64 (LeanSVM.AccountView.dataPtr target) 0
        else s1
      ((((s2.writeU64 (target + ABI.accDataLenOffset) 0).writeU64
          (LeanSVM.AccountView.ownerPtr target) 0).writeU64
          (LeanSVM.AccountView.ownerPtr target + 8) 0).writeU64
          (LeanSVM.AccountView.ownerPtr target + 16) 0).writeU64
          (LeanSVM.AccountView.ownerPtr target + 24) 0 := by
  unfold Geppetto.AccountView.close at h
  dsimp only [bind, SolanaM.bind] at h
  cases hw1 : Geppetto.AccountView.requireWritable target
      Geppetto.ProgramError.invalidAccountData s with
  | err _ _ => rw [hw1] at h; cases h
  | ok _ sw1 =>
    rw [hw1] at h; dsimp only at h
    rcases (Geppetto.Verify.requireWritable_ok_iff target _ s sw1).mp hw1 with
      ⟨hsw1, hWt⟩
    rw [hsw1] at h
    cases hw2 : Geppetto.AccountView.requireWritable recipient
        Geppetto.ProgramError.invalidAccountData s with
    | err _ _ => rw [hw2] at h; cases h
    | ok _ sw2 =>
      rw [hw2] at h; dsimp only at h
      rcases (Geppetto.Verify.requireWritable_ok_iff recipient _ s sw2).mp hw2 with
        ⟨hsw2, hWr⟩
      rw [hsw2] at h
      cases hsame : pubkeyEq (LeanSVM.AccountView.keyPtr target)
          (LeanSVM.AccountView.keyPtr recipient) s with
      | err _ _ => rw [hsame] at h; cases h
      | ok isSame ss =>
        rw [hsame] at h; dsimp only at h
        have hspec := (LeanSVM.Verify.pubkeyEq_ok_iff _ _ isSame s ss).mp hsame
        rw [hspec.2] at h
        cases isSame
        · simp only [Bool.not_false, ↓reduceIte, SolanaM.require, SolanaM.pure] at h
          have hkeys : readPubkey s (LeanSVM.AccountView.keyPtr target) ≠
              readPubkey s (LeanSVM.AccountView.keyPtr recipient) := by
            intro heq
            rw [heq] at hspec
            simp at hspec
          unfold LeanSVM.AccountView.lamports LeanSVM.rawLoadU64 at h
          dsimp only at h
          cases hadd : checkedAdd64 (s.readU64 (recipient + ABI.accLamportsOffset))
              (s.readU64 (target + ABI.accLamportsOffset)) s with
          | err _ _ => rw [hadd] at h; cases h
          | ok newRec sadd =>
            rw [hadd] at h
            have haddspec :=
              (LeanSVM.Verify.checkedAdd64_ok_iff _ _ newRec s sadd).mp hadd
            rw [haddspec.2.2.2] at h
            unfold LeanSVM.AccountView.setLamports LeanSVM.AccountView.dataLen
              LeanSVM.rawLoadU64 LeanSVM.rawStoreU64 at h
            dsimp only [bind, SolanaM.bind] at h
            obtain ⟨hnoovf, rfl, -, -⟩ := haddspec
            refine ⟨hWt, hWr, hkeys, hnoovf, ?_⟩
            by_cases hdlen :
                ((s.writeU64 (target + ABI.accLamportsOffset) 0).writeU64
                  (recipient + ABI.accLamportsOffset)
                  (s.readU64 (recipient + ABI.accLamportsOffset) +
                    s.readU64 (target + ABI.accLamportsOffset))).readU64
                  (target + ABI.accDataLenOffset) ≥ 8
            · simp only [hdlen, ↓reduceIte] at h
              cases h
              simp only [hdlen, ↓reduceIte]
            · simp only [hdlen, ↓reduceIte] at h
              cases h
              simp only [hdlen, ↓reduceIte]
        · simp [SolanaM.require, SolanaM.fail] at h


/-- Peel one disjoint `writeU64` off a `readU64` goal; side conditions are
    discharged by `omega` from the address facts in context. -/
macro "peel_read" : tactic =>
  `(tactic|
    (refine Eq.trans (readU64_writeU64_disjoint_span _ _ _ _ ?_ ?_ ?_) ?_
     · omega
     · omega
     · unfold spansDisjoint; omega))

/-- Peel one `writeU64` not covering the read byte off a `mem` goal. -/
macro "peel_mem" : tactic =>
  `(tactic|
    (refine Eq.trans (mem_writeU64_outside_span _ _ _ _ ?_ ?_) ?_
     · omega
     · unfold inSpan; omega))



/-- Address-arithmetic facts for `omega`, from the bound/disjointness hyps. -/
macro "close_facts" t:ident r:ident ht:ident hr:ident hdj:ident : tactic =>
  `(tactic|
    (have htgt' : ($t).toNat ≤ 2 ^ 64 - 256 := by
       have hle := UInt64.le_iff_toNat_le.mp ($ht)
       have hl : (0xFFFFFFFFFFFFFF00 : UInt64).toNat = 2 ^ 64 - 256 := by decide
       omega
     have hrec' : (($r) + ABI.accLamportsOffset).toNat ≤ 2 ^ 64 - 9 := by
       have hle := UInt64.le_iff_toNat_le.mp ($hr)
       have hl : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
       omega
     have h8 : (8 : UInt64).toNat = 8 := rfl
     have h16 : (16 : UInt64).toNat = 16 := rfl
     have h24 : (24 : UInt64).toNat = 24 := rfl
     have h40 : (ABI.accOwnerOffset).toNat = 40 := rfl
     have h72 : (ABI.accLamportsOffset).toNat = 72 := rfl
     have h80 : (ABI.accDataLenOffset).toNat = 80 := rfl
     have h88 : (ABI.accDataOffset).toNat = 88 := rfl
     have ht40 : (($t) + ABI.accOwnerOffset).toNat = ($t).toNat + 40 :=
       u64_add_toNat_noWrap (by omega)
     have ht72 : (($t) + ABI.accLamportsOffset).toNat = ($t).toNat + 72 :=
       u64_add_toNat_noWrap (by omega)
     have ht80 : (($t) + ABI.accDataLenOffset).toNat = ($t).toNat + 80 :=
       u64_add_toNat_noWrap (by omega)
     have ht88 : (($t) + ABI.accDataOffset).toNat = ($t).toNat + 88 :=
       u64_add_toNat_noWrap (by omega)
     have hown : (LeanSVM.AccountView.ownerPtr ($t)).toNat = ($t).toNat + 40 := ht40
     have hown8 : (LeanSVM.AccountView.ownerPtr ($t) + 8).toNat =
         ($t).toNat + 48 := by
       rw [u64_add_toNat_noWrap (by omega)]; omega
     have hown16 : (LeanSVM.AccountView.ownerPtr ($t) + 16).toNat =
         ($t).toNat + 56 := by
       rw [u64_add_toNat_noWrap (by omega)]; omega
     have hown24 : (LeanSVM.AccountView.ownerPtr ($t) + 24).toNat =
         ($t).toNat + 64 := by
       rw [u64_add_toNat_noWrap (by omega)]; omega
     have hdata : (LeanSVM.AccountView.dataPtr ($t)).toNat = ($t).toNat + 88 := ht88
     have hdisj' : (($r) + ABI.accLamportsOffset).toNat + 8 ≤ ($t).toNat + 40 ∨
         ($t).toNat + 96 ≤ (($r) + ABI.accLamportsOffset).toNat := by
       rcases ($hdj) with hd | hd
       · left
         have hle := UInt64.le_iff_toNat_le.mp hd
         rw [u64_add_toNat_noWrap (by omega :
           (($r) + ABI.accLamportsOffset).toNat + (8 : UInt64).toNat < 2 ^ 64)] at hle
         omega
       · right
         have hle := UInt64.le_iff_toNat_le.mp hd
         rw [u64_add_toNat_noWrap (by omega :
           (($t) + ABI.accDataOffset).toNat + (8 : UInt64).toNat < 2 ^ 64)] at hle
         omega))


private theorem close_target_lamports_zero (target recipient : LeanSVM.AccountView) (s s' : SvmState)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00)
    (hrec : recipient + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hdisj : recipient + ABI.accLamportsOffset + 8 ≤ target + ABI.accOwnerOffset ∨
      target + ABI.accDataOffset + 8 ≤ recipient + ABI.accLamportsOffset)
    (h : Geppetto.AccountView.close target recipient s = .ok () s') :
    s'.readU64 (target + ABI.accLamportsOffset) = 0 := by
  rcases close_state_exact target recipient s s' h with ⟨-, -, -, -, hs'⟩
  close_facts target recipient htgt hrec hdisj
  rw [hs']; dsimp only
  clear hs' h htgt hrec hdisj
  peel_read; peel_read; peel_read; peel_read; peel_read
  by_cases hd : ((s.writeU64 (target + ABI.accLamportsOffset) 0).writeU64
        (recipient + ABI.accLamportsOffset)
        (s.readU64 (recipient + ABI.accLamportsOffset) +
          s.readU64 (target + ABI.accLamportsOffset))).readU64
        (target + ABI.accDataLenOffset) ≥ 8
  · simp only [hd, ↓reduceIte]
    peel_read; peel_read
    rw [SvmState.readU64_writeU64_same]
  · simp only [hd, ↓reduceIte]
    peel_read
    rw [SvmState.readU64_writeU64_same]

private theorem close_recipient_credited (target recipient : LeanSVM.AccountView) (s s' : SvmState)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00)
    (hrec : recipient + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hdisj : recipient + ABI.accLamportsOffset + 8 ≤ target + ABI.accOwnerOffset ∨
      target + ABI.accDataOffset + 8 ≤ recipient + ABI.accLamportsOffset)
    (h : Geppetto.AccountView.close target recipient s = .ok () s') :
    s'.readU64 (recipient + ABI.accLamportsOffset) =
      s.readU64 (recipient + ABI.accLamportsOffset) +
        s.readU64 (target + ABI.accLamportsOffset) := by
  rcases close_state_exact target recipient s s' h with ⟨-, -, -, -, hs'⟩
  close_facts target recipient htgt hrec hdisj
  rw [hs']; dsimp only
  clear hs' h htgt hrec hdisj
  peel_read; peel_read; peel_read; peel_read; peel_read
  by_cases hd : ((s.writeU64 (target + ABI.accLamportsOffset) 0).writeU64
        (recipient + ABI.accLamportsOffset)
        (s.readU64 (recipient + ABI.accLamportsOffset) +
          s.readU64 (target + ABI.accLamportsOffset))).readU64
        (target + ABI.accDataLenOffset) ≥ 8
  · simp only [hd, ↓reduceIte]
    peel_read
    rw [SvmState.readU64_writeU64_same]
  · simp only [hd, ↓reduceIte]
    rw [SvmState.readU64_writeU64_same]

private theorem close_data_len_zero (target recipient : LeanSVM.AccountView) (s s' : SvmState)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00)
    (hrec : recipient + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hdisj : recipient + ABI.accLamportsOffset + 8 ≤ target + ABI.accOwnerOffset ∨
      target + ABI.accDataOffset + 8 ≤ recipient + ABI.accLamportsOffset)
    (h : Geppetto.AccountView.close target recipient s = .ok () s') :
    s'.readU64 (target + ABI.accDataLenOffset) = 0 := by
  rcases close_state_exact target recipient s s' h with ⟨-, -, -, -, hs'⟩
  close_facts target recipient htgt hrec hdisj
  rw [hs']; dsimp only
  clear hs' h htgt hrec hdisj
  peel_read; peel_read; peel_read; peel_read
  rw [SvmState.readU64_writeU64_same]


private theorem close_owner_zero_0 (target recipient : LeanSVM.AccountView) (s s' : SvmState)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00)
    (hrec : recipient + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hdisj : recipient + ABI.accLamportsOffset + 8 ≤ target + ABI.accOwnerOffset ∨
      target + ABI.accDataOffset + 8 ≤ recipient + ABI.accLamportsOffset)
    (h : Geppetto.AccountView.close target recipient s = .ok () s') (k : UInt64) (hk : k.toNat < 8) :
    s'.mem (target + ABI.accOwnerOffset + k) = 0 := by
  rcases close_state_exact target recipient s s' h with ⟨-, -, -, -, hs'⟩
  close_facts target recipient htgt hrec hdisj
  have hx : (target + ABI.accOwnerOffset + k).toNat =
      target.toNat + 40 + k.toNat := by
    rw [u64_add_toNat_noWrap (by omega)]; omega
  rw [hs']; dsimp only
  clear hs' h htgt hrec hdisj
  peel_mem; peel_mem; peel_mem
  exact LeanSVM.CPI.mem_writeU64_zero_inside _ _ _ (by omega) (by omega) (by omega)

private theorem close_owner_zero_1 (target recipient : LeanSVM.AccountView) (s s' : SvmState)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00)
    (hrec : recipient + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hdisj : recipient + ABI.accLamportsOffset + 8 ≤ target + ABI.accOwnerOffset ∨
      target + ABI.accDataOffset + 8 ≤ recipient + ABI.accLamportsOffset)
    (h : Geppetto.AccountView.close target recipient s = .ok () s') (k : UInt64) (hk : 8 ≤ k.toNat ∧ k.toNat < 16) :
    s'.mem (target + ABI.accOwnerOffset + k) = 0 := by
  rcases close_state_exact target recipient s s' h with ⟨-, -, -, -, hs'⟩
  close_facts target recipient htgt hrec hdisj
  have hx : (target + ABI.accOwnerOffset + k).toNat =
      target.toNat + 40 + k.toNat := by
    rw [u64_add_toNat_noWrap (by omega)]; omega
  rw [hs']; dsimp only
  clear hs' h htgt hrec hdisj
  peel_mem; peel_mem
  exact LeanSVM.CPI.mem_writeU64_zero_inside _ _ _ (by omega) (by omega) (by omega)

private theorem close_owner_zero_2 (target recipient : LeanSVM.AccountView) (s s' : SvmState)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00)
    (hrec : recipient + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hdisj : recipient + ABI.accLamportsOffset + 8 ≤ target + ABI.accOwnerOffset ∨
      target + ABI.accDataOffset + 8 ≤ recipient + ABI.accLamportsOffset)
    (h : Geppetto.AccountView.close target recipient s = .ok () s') (k : UInt64) (hk : 16 ≤ k.toNat ∧ k.toNat < 24) :
    s'.mem (target + ABI.accOwnerOffset + k) = 0 := by
  rcases close_state_exact target recipient s s' h with ⟨-, -, -, -, hs'⟩
  close_facts target recipient htgt hrec hdisj
  have hx : (target + ABI.accOwnerOffset + k).toNat =
      target.toNat + 40 + k.toNat := by
    rw [u64_add_toNat_noWrap (by omega)]; omega
  rw [hs']; dsimp only
  clear hs' h htgt hrec hdisj
  peel_mem
  exact LeanSVM.CPI.mem_writeU64_zero_inside _ _ _ (by omega) (by omega) (by omega)

private theorem close_owner_zero_3 (target recipient : LeanSVM.AccountView) (s s' : SvmState)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00)
    (hrec : recipient + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hdisj : recipient + ABI.accLamportsOffset + 8 ≤ target + ABI.accOwnerOffset ∨
      target + ABI.accDataOffset + 8 ≤ recipient + ABI.accLamportsOffset)
    (h : Geppetto.AccountView.close target recipient s = .ok () s') (k : UInt64) (hk : 24 ≤ k.toNat ∧ k.toNat < 32) :
    s'.mem (target + ABI.accOwnerOffset + k) = 0 := by
  rcases close_state_exact target recipient s s' h with ⟨-, -, -, -, hs'⟩
  close_facts target recipient htgt hrec hdisj
  have hx : (target + ABI.accOwnerOffset + k).toNat =
      target.toNat + 40 + k.toNat := by
    rw [u64_add_toNat_noWrap (by omega)]; omega
  rw [hs']; dsimp only
  clear hs' h htgt hrec hdisj
  exact LeanSVM.CPI.mem_writeU64_zero_inside _ _ _ (by omega) (by omega) (by omega)

private theorem close_owner_zero (target recipient : LeanSVM.AccountView) (s s' : SvmState)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00)
    (hrec : recipient + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hdisj : recipient + ABI.accLamportsOffset + 8 ≤ target + ABI.accOwnerOffset ∨
      target + ABI.accDataOffset + 8 ≤ recipient + ABI.accLamportsOffset)
    (h : Geppetto.AccountView.close target recipient s = .ok () s') :
    ∀ k : UInt64, k < 32 → s'.mem (target + ABI.accOwnerOffset + k) = 0 := by
  intro k hk
  have hk' : k.toNat < 32 := by
    have hlt := UInt64.lt_iff_toNat_lt.mp hk
    have hl : (32 : UInt64).toNat = 32 := rfl
    omega
  by_cases h1 : k.toNat < 8
  · exact close_owner_zero_0 target recipient s s' htgt hrec hdisj h k h1
  · by_cases h2 : k.toNat < 16
    · exact close_owner_zero_1 target recipient s s' htgt hrec hdisj h k ⟨by omega, h2⟩
    · by_cases h3 : k.toNat < 24
      · exact close_owner_zero_2 target recipient s s' htgt hrec hdisj h k ⟨by omega, h3⟩
      · exact close_owner_zero_3 target recipient s s' htgt hrec hdisj h k ⟨by omega, hk'⟩

open LeanSVM in
theorem Geppetto.Verify.close_exact (target recipient : AccountView) (s s' : SvmState)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00)
    (hrec : recipient + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hdisj : recipient + ABI.accLamportsOffset + 8 ≤ target + ABI.accOwnerOffset ∨
      target + ABI.accDataOffset + 8 ≤ recipient + ABI.accLamportsOffset)
    (h : Geppetto.AccountView.close target recipient s = .ok () s') :
    s'.readU64 (target + ABI.accLamportsOffset) = 0 ∧
    s'.readU64 (recipient + ABI.accLamportsOffset) =
      s.readU64 (recipient + ABI.accLamportsOffset) + s.readU64 (target + ABI.accLamportsOffset) ∧
    s'.readU64 (target + ABI.accDataLenOffset) = 0 ∧
    ∀ k : UInt64, k < 32 → s'.mem (target + ABI.accOwnerOffset + k) = 0 :=
  ⟨close_target_lamports_zero target recipient s s' htgt hrec hdisj h,
   close_recipient_credited target recipient s s' htgt hrec hdisj h,
   close_data_len_zero target recipient s s' htgt hrec hdisj h,
   close_owner_zero target recipient s s' htgt hrec hdisj h⟩
