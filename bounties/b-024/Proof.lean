import SVM.SBPF.Execute

open SVM.SBPF SVM.SBPF.Memory in
theorem SVM.SBPF.step_ldx_after_stx_same_addr (s : State) (w : Width)
    (dst src dst' src' : Reg) (off off' : Int)
    (notFp : dst' ≠ .r10)
    (writable : s.regions.containsWritable (effectiveAddr (s.regs.get dst) off) w.bytes = true)
    (sameAddr : effectiveAddr (s.regs.get src') off' = effectiveAddr (s.regs.get dst) off) :
    (step (.ldx w dst' src' off') (step (.stx w dst off src) s)).regs.get dst' =
      s.regs.get src % 2 ^ (w.bytes * 8) := by
  -- A writable data region is in range, so the following load succeeds.
  have hrange :
      s.regions.containsRange (effectiveAddr (s.regs.get dst) off) w.bytes = true := by
    have hw := writable
    unfold Memory.RegionTable.containsWritable at hw
    unfold Memory.RegionTable.containsRange
    rw [List.any_eq_true] at hw ⊢
    obtain ⟨r, hr, h⟩ := hw
    refine ⟨r, hr, ?_⟩
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨h.1.1, h.2⟩
  -- Same-width read-after-write round trip at every width.
  have hround : ∀ (mem : Memory.Mem) (addr val : Nat),
      readByWidth (writeByWidth mem addr (val % 2 ^ (w.bytes * 8)) w) addr w =
        val % 2 ^ (w.bytes * 8) := by
    intro mem addr val
    cases w with
    | byte =>
      simpa [readByWidth, writeByWidth, Width.bytes] using
        readU8_writeU8_same mem addr _ (Nat.mod_lt _ (by decide))
    | half =>
      have h : val % 2 ^ (2 * 8) < 2 ^ 16 := Nat.mod_lt _ (by decide)
      simp only [readByWidth, writeByWidth, Width.bytes]
      unfold readU16
      show (writeU16 mem addr (val % 2 ^ (2 * 8))).read addr % 256 +
          (writeU16 mem addr (val % 2 ^ (2 * 8))).read (addr + 1) % 256 * 0x100 = _
      rw [writeU16_read_at_0, writeU16_read_at_1]
      omega
    | word =>
      simpa [readByWidth, writeByWidth, Width.bytes] using
        readU32_writeU32_same mem addr _ (Nat.mod_lt _ (by decide))
    | dword =>
      simpa [readByWidth, writeByWidth, Width.bytes] using
        readU64_writeU64_same mem addr _ (Nat.mod_lt _ (by decide))
  -- The store succeeds by `writable` and changes only memory (and pc).
  have hstx : step (.stx w dst off src) s =
      { s with
        mem := writeByWidth s.mem (effectiveAddr (s.regs.get dst) off)
          (s.regs.get src % 2 ^ (w.bytes * 8)) w,
        pc := s.pc + 1 } := by
    simp only [step, writable, ↓reduceIte]
  rw [hstx]
  -- Registers and regions are unchanged by the store, so by `sameAddr`
  -- and `hrange` the load succeeds and reads back the stored value.
  simp only [step, sameAddr, hrange, ↓reduceIte]
  show (s.regs.set dst'
      (readByWidth
        (writeByWidth s.mem (effectiveAddr (s.regs.get dst) off)
          (s.regs.get src % 2 ^ (w.bytes * 8)) w)
        (effectiveAddr (s.regs.get dst) off) w)).get dst' = _
  rw [RegFile.get_set_self _ _ _ notFp, hround]
