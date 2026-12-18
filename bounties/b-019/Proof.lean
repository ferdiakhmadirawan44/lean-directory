import LeanBunker.Action
import LeanSVM.Verify.Specs

open LeanSVM LeanSVM.Verify

namespace LeanBunker.Action

/-- Exact inversion of `takeOpt`: it succeeds only when the flag byte at `p + off`
    is `0` (absent, next offset `off + 1`) or `1` (present, value fits, next offset
    `off + 1 + size`), and it never changes the state. -/
theorem takeOpt_ok {p len off size : UInt64} {r : Bool × UInt64 × UInt64} {s s' : SvmState}
    (h : takeOpt p len off size s = .ok r s') :
    s' = s ∧ off < len ∧
    ((s.readU8 (p + off) = 0 ∧ r = (false, 0, off + 1)) ∨
     (s.readU8 (p + off) = 1 ∧ off + 1 + size ≤ len ∧
      r = (true, off + 1, off + 1 + size))) := by
  unfold takeOpt at h
  rw [bind_ok_iff] at h
  obtain ⟨u, s1, hu, h⟩ := h
  rw [require_ok_iff] at hu
  obtain ⟨hoff, hs1⟩ := hu
  subst s1
  rw [bind_ok_iff] at h
  obtain ⟨flag, s2, hflag, h⟩ := h
  rw [loadU8_ok_iff] at hflag
  obtain ⟨hflag, hs2⟩ := hflag
  subst s2
  have hoff' : off < len := by simpa using hoff
  by_cases hf0 : flag = 0
  · have hc : (flag == 0) = true := by simp [hf0]
    rw [ite_eq_left hc] at h
    rw [pure_ok_iff] at h
    obtain ⟨hr, hs'⟩ := h
    exact ⟨hs', hoff', Or.inl ⟨by rw [← hflag, hf0], hr⟩⟩
  · have hc : ¬ (flag == 0) = true := by simp [hf0]
    rw [ite_eq_right hc] at h
    rw [bind_ok_iff] at h
    obtain ⟨u2, s3, hu2, h⟩ := h
    rw [require_ok_iff] at hu2
    obtain ⟨hcond, hs3⟩ := hu2
    subst s3
    rw [pure_ok_iff] at h
    obtain ⟨hr, hs'⟩ := h
    rw [Bool.and_eq_true] at hcond
    obtain ⟨hf1, hle⟩ := hcond
    have hflag1 : flag = 1 := by simpa using hf1
    have hle' : off + 1 + size ≤ len := by simpa using hle
    exact ⟨hs', hoff', Or.inr ⟨by rw [← hflag, hflag1], hle', hr⟩⟩


/-- Exact inversion of `decode`: a successful decode never changes the state, the
    tag is the byte at `p + 0`, and each variant occurs only at its exact encoded
    length. For `SetLockup` the three option flags (at offsets `33`, `o1`, `o2`)
    are each `0` or `1`, the offsets advance by exactly `1` (absent) or
    `1 + size` (present), the final offset is exactly `len` (so `36 ≤ len ≤ 84`),
    and every field of the view is pinned down. -/
theorem decode_ok {p len : UInt64} {v : ActionView} {s s' : SvmState}
    (h : decode p len s = .ok v s') :
    s' = s ∧ 1 ≤ len ∧ v.tag = s.readU8 (p + 0) ∧
    ((v.tag = 0 ∧ len = 73 ∧
        v = { tag := 0, stake := p + 1, target := p + 33,
              lamports := s.readU64 (p + 65) }) ∨
     (v.tag = 1 ∧ len = 65 ∧
        v = { tag := 1, stake := p + 1, target := p + 33 }) ∨
     (v.tag = 2 ∧ ∃ o1 o2 : UInt64,
        (s.readU8 (p + 33) = 0 ∨ s.readU8 (p + 33) = 1) ∧
        (s.readU8 (p + o1) = 0 ∨ s.readU8 (p + o1) = 1) ∧
        (s.readU8 (p + o2) = 0 ∨ s.readU8 (p + o2) = 1) ∧
        ((s.readU8 (p + 33) = 0 ∧ o1 = 34) ∨ (s.readU8 (p + 33) = 1 ∧ o1 = 42)) ∧
        ((s.readU8 (p + o1) = 0 ∧ o2 = o1 + 1) ∨
         (s.readU8 (p + o1) = 1 ∧ o2 = o1 + 9)) ∧
        ((s.readU8 (p + o2) = 0 ∧ len = o2 + 1) ∨
         (s.readU8 (p + o2) = 1 ∧ len = o2 + 33)) ∧
        36 ≤ len ∧ len ≤ 84 ∧
        v.stake = p + 1 ∧
        (v.hasUnixTs = true ↔ s.readU8 (p + 33) = 1) ∧
        v.unixTs = (if s.readU8 (p + 33) = 1 then s.readU64 (p + 34) else 0) ∧
        (v.hasEpoch = true ↔ s.readU8 (p + o1) = 1) ∧
        v.epoch = (if s.readU8 (p + o1) = 1 then s.readU64 (p + (o1 + 1)) else 0) ∧
        (v.hasCustodian = true ↔ s.readU8 (p + o2) = 1) ∧
        v.custodian = (if s.readU8 (p + o2) = 1 then p + (o2 + 1) else 0) ∧
        v.target = 0 ∧ v.lamports = 0 ∧ v.index = 0 ∧ v.rawPk = 0 ∧
        v.threshold = 0) ∨
     (v.tag = 3 ∧ len = 899 ∧
        v = { tag := 3, index := s.readU8 (p + 1), rawPk := p + 2 }) ∨
     (v.tag = 4 ∧ len = 2 ∧
        v = { tag := 4, threshold := s.readU8 (p + 1) })) := by
  unfold decode at h
  rw [bind_ok_iff] at h
  obtain ⟨u, s1, hu, h⟩ := h
  rw [require_ok_iff] at hu
  obtain ⟨hlen1, hs1⟩ := hu
  subst s1
  have hlen1' : 1 ≤ len := by simpa using hlen1
  rw [bind_ok_iff] at h
  obtain ⟨tag, s2, htag, h⟩ := h
  rw [loadU8_ok_iff] at htag
  obtain ⟨htag, hs2⟩ := htag
  subst s2
  by_cases h0 : tag = 0
  · -- Withdraw, len = 73
    have hc : (tag == TAG_WITHDRAW) = true := by simp [h0]
    rw [ite_eq_left hc] at h
    rw [bind_ok_iff] at h
    obtain ⟨u2, s3, hu2, h⟩ := h
    rw [require_ok_iff] at hu2
    obtain ⟨hlen, hs3⟩ := hu2
    subst s3
    have hlen' : len = 73 := by simpa using hlen
    rw [bind_ok_iff] at h
    obtain ⟨lamports, s4, hlam, h⟩ := h
    rw [loadU64_ok_iff] at hlam
    obtain ⟨hlam, hs4⟩ := hlam
    subst s4
    rw [pure_ok_iff] at h
    obtain ⟨hv, hs'⟩ := h
    have hvtag : v.tag = s.readU8 (p + 0) := by rw [hv]; exact htag
    exact ⟨hs', hlen1', hvtag, Or.inl ⟨by rw [hv]; exact h0, hlen',
      by rw [hv, h0, hlam]⟩⟩
  by_cases h1 : tag = 1
  · -- AuthorizeWithdrawer, len = 65
    have hc0 : ¬ (tag == TAG_WITHDRAW) = true := by simp [h0]
    have hc1 : (tag == TAG_AUTHORIZE_WITHDRAWER) = true := by simp [h1]
    rw [ite_eq_right hc0, ite_eq_left hc1] at h
    rw [bind_ok_iff] at h
    obtain ⟨u2, s3, hu2, h⟩ := h
    rw [require_ok_iff] at hu2
    obtain ⟨hlen, hs3⟩ := hu2
    subst s3
    have hlen' : len = 65 := by simpa using hlen
    rw [pure_ok_iff] at h
    obtain ⟨hv, hs'⟩ := h
    have hvtag : v.tag = s.readU8 (p + 0) := by rw [hv]; exact htag
    exact ⟨hs', hlen1', hvtag, Or.inr (Or.inl ⟨by rw [hv]; exact h1, hlen',
      by rw [hv, h1]⟩)⟩
  by_cases h2 : tag = 2
  · -- SetLockup, three options, final offset exactly len
    have hc0 : ¬ (tag == TAG_WITHDRAW) = true := by simp [h0]
    have hc1 : ¬ (tag == TAG_AUTHORIZE_WITHDRAWER) = true := by simp [h1]
    have hc2 : (tag == TAG_SET_LOCKUP) = true := by simp [h2]
    rw [ite_eq_right hc0, ite_eq_right hc1, ite_eq_left hc2] at h
    rw [bind_ok_iff] at h
    obtain ⟨⟨hasUnixTs, tsOff, o1⟩, s3, hr1, h⟩ := h
    obtain ⟨hs3, -, hcase1⟩ := takeOpt_ok hr1
    subst s3
    dsimp only [] at h
    rw [bind_ok_iff] at h
    obtain ⟨⟨hasEpoch, epOff, o2⟩, s4, hr2, h⟩ := h
    obtain ⟨hs4, -, hcase2⟩ := takeOpt_ok hr2
    subst s4
    dsimp only [] at h
    rw [bind_ok_iff] at h
    obtain ⟨⟨hasCustodian, cuOff, o3⟩, s5, hr3, h⟩ := h
    obtain ⟨hs5, -, hcase3⟩ := takeOpt_ok hr3
    subst s5
    dsimp only [] at h
    rw [bind_ok_iff] at h
    obtain ⟨u2, s6, hu2, h⟩ := h
    rw [require_ok_iff] at hu2
    obtain ⟨ho3len, hs6⟩ := hu2
    subst s6
    have ho3len' : o3 = len := by simpa using ho3len
    -- unixTs / epoch loads (or 0). Do-notation pushed the continuation into
    -- the if-branches, so split on the two Bools and invert each branch with
    -- `bind_ok_iff`; the four cases are handled uniformly.
    have hex : ∃ unixTs epoch : UInt64,
        unixTs = (if hasUnixTs = true then s.readU64 (p + tsOff) else 0) ∧
        epoch = (if hasEpoch = true then s.readU64 (p + epOff) else 0) ∧
        v = { tag := tag, stake := p + 1, hasUnixTs := hasUnixTs,
              unixTs := unixTs, hasEpoch := hasEpoch, epoch := epoch,
              hasCustodian := hasCustodian,
              custodian := if hasCustodian = true then p + cuOff else 0 } ∧
        s' = s := by
      by_cases hb1 : hasUnixTs = true <;> by_cases hb2 : hasEpoch = true <;>
        (first | rw [ite_eq_left hb1] at h | rw [ite_eq_right hb1] at h) <;>
        rw [bind_ok_iff] at h <;>
        obtain ⟨unixTs, s7, hunix, h⟩ := h <;>
        (first | rw [loadU64_ok_iff] at hunix | rw [pure_ok_iff] at hunix) <;>
        obtain ⟨hunix1, hs7⟩ := hunix <;> subst s7 <;> (try dsimp only [] at h) <;>
        (first | rw [ite_eq_left hb2] at h | rw [ite_eq_right hb2] at h) <;>
        rw [bind_ok_iff] at h <;>
        obtain ⟨epoch, s8, hepoch, h⟩ := h <;>
        (first | rw [loadU64_ok_iff] at hepoch | rw [pure_ok_iff] at hepoch) <;>
        obtain ⟨hepoch1, hs8⟩ := hepoch <;> subst s8 <;> (try dsimp only [] at h) <;>
        rw [pure_ok_iff] at h <;>
        obtain ⟨hv, hs'⟩ := h <;>
        exact ⟨unixTs, epoch,
          (by first | (rw [ite_eq_left hb1]; exact hunix1)
                    | (rw [ite_eq_right hb1]; exact hunix1)),
          (by first | (rw [ite_eq_left hb2]; exact hepoch1)
                    | (rw [ite_eq_right hb2]; exact hepoch1)), hv, hs'⟩
    obtain ⟨unixTs, epoch, hunixEq, hepochEq, hv, hs'⟩ := hex
    -- Unpack the three option cases into flag/offset facts.
    have hc1' : (s.readU8 (p + 33) = 0 ∧ hasUnixTs = false ∧ tsOff = 0 ∧ o1 = 34) ∨
        (s.readU8 (p + 33) = 1 ∧ hasUnixTs = true ∧ tsOff = 34 ∧ o1 = 42) := by
      rcases hcase1 with ⟨hf, hr⟩ | ⟨hf, -, hr⟩ <;>
        simp only [Prod.mk.injEq] at hr
      · obtain ⟨h1, h2, h3⟩ := hr
        exact Or.inl ⟨hf, h1, h2, by rw [h3]; decide⟩
      · obtain ⟨h1, h2, h3⟩ := hr
        exact Or.inr ⟨hf, h1, by rw [h2]; decide, by rw [h3]; decide⟩
    have hc2' : (s.readU8 (p + o1) = 0 ∧ hasEpoch = false ∧ epOff = 0 ∧ o2 = o1 + 1) ∨
        (s.readU8 (p + o1) = 1 ∧ hasEpoch = true ∧ epOff = o1 + 1 ∧ o2 = o1 + 9) := by
      rcases hcase2 with ⟨hf, hr⟩ | ⟨hf, -, hr⟩ <;>
        simp only [Prod.mk.injEq] at hr
      · obtain ⟨h1, h2, h3⟩ := hr
        exact Or.inl ⟨hf, h1, h2, h3⟩
      · obtain ⟨h1, h2, h3⟩ := hr
        exact Or.inr ⟨hf, h1, h2, by rw [h3]; exact UInt64.add_assoc o1 1 8⟩
    have hc3' : (s.readU8 (p + o2) = 0 ∧ hasCustodian = false ∧ cuOff = 0 ∧
          len = o2 + 1) ∨
        (s.readU8 (p + o2) = 1 ∧ hasCustodian = true ∧ cuOff = o2 + 1 ∧
          len = o2 + 33) := by
      rcases hcase3 with ⟨hf, hr⟩ | ⟨hf, -, hr⟩ <;>
        simp only [Prod.mk.injEq] at hr
      · obtain ⟨h1, h2, h3⟩ := hr
        exact Or.inl ⟨hf, h1, h2, by rw [← ho3len', h3]⟩
      · obtain ⟨h1, h2, h3⟩ := hr
        exact Or.inr ⟨hf, h1, h2, by rw [← ho3len', h3]; exact UInt64.add_assoc o2 1 32⟩
    have hvtag : v.tag = s.readU8 (p + 0) := by rw [hv]; exact htag
    refine ⟨hs', hlen1', hvtag, Or.inr (Or.inr (Or.inl ⟨by rw [hv]; exact h2,
      o1, o2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_⟩))⟩
    · rcases hc1' with ⟨hf, -⟩ | ⟨hf, -⟩
      · exact Or.inl hf
      · exact Or.inr hf
    · rcases hc2' with ⟨hf, -⟩ | ⟨hf, -⟩
      · exact Or.inl hf
      · exact Or.inr hf
    · rcases hc3' with ⟨hf, -⟩ | ⟨hf, -⟩
      · exact Or.inl hf
      · exact Or.inr hf
    · rcases hc1' with ⟨hf, -, -, ho⟩ | ⟨hf, -, -, ho⟩
      · exact Or.inl ⟨hf, ho⟩
      · exact Or.inr ⟨hf, ho⟩
    · rcases hc2' with ⟨hf, -, -, ho⟩ | ⟨hf, -, -, ho⟩
      · exact Or.inl ⟨hf, ho⟩
      · exact Or.inr ⟨hf, ho⟩
    · rcases hc3' with ⟨hf, -, -, ho⟩ | ⟨hf, -, -, ho⟩
      · exact Or.inl ⟨hf, ho⟩
      · exact Or.inr ⟨hf, ho⟩
    · rcases hc1' with ⟨-, -, -, ho1⟩ | ⟨-, -, -, ho1⟩ <;>
        rcases hc2' with ⟨-, -, -, ho2⟩ | ⟨-, -, -, ho2⟩ <;>
        rcases hc3' with ⟨-, -, -, hlen⟩ | ⟨-, -, -, hlen⟩ <;>
        rw [hlen, ho2, ho1] <;> decide
    · rcases hc1' with ⟨-, -, -, ho1⟩ | ⟨-, -, -, ho1⟩ <;>
        rcases hc2' with ⟨-, -, -, ho2⟩ | ⟨-, -, -, ho2⟩ <;>
        rcases hc3' with ⟨-, -, -, hlen⟩ | ⟨-, -, -, hlen⟩ <;>
        rw [hlen, ho2, ho1] <;> decide
    · rw [hv]
    · rw [hv]
      rcases hc1' with ⟨hf, hh, -⟩ | ⟨hf, hh, -⟩ <;> simp [hf, hh]
    · rw [hv, hunixEq]
      rcases hc1' with ⟨hf, hh, hts, -⟩ | ⟨hf, hh, hts, -⟩ <;> simp [hf, hh, hts]
    · rw [hv]
      rcases hc2' with ⟨hf, hh, -⟩ | ⟨hf, hh, -⟩ <;> simp [hf, hh]
    · rw [hv, hepochEq]
      rcases hc2' with ⟨hf, hh, hep, -⟩ | ⟨hf, hh, hep, -⟩ <;> simp [hf, hh, hep]
    · rw [hv]
      rcases hc3' with ⟨hf, hh, -⟩ | ⟨hf, hh, -⟩ <;> simp [hf, hh]
    · rw [hv]
      rcases hc3' with ⟨hf, hh, hcu, -⟩ | ⟨hf, hh, hcu, -⟩ <;> simp [hf, hh, hcu]
    · rw [hv]
    · rw [hv]
    · rw [hv]
    · rw [hv]
    · rw [hv]
  by_cases h3 : tag = 3
  · -- ReplaceKey, len = 899
    have hc0 : ¬ (tag == TAG_WITHDRAW) = true := by simp [h0]
    have hc1 : ¬ (tag == TAG_AUTHORIZE_WITHDRAWER) = true := by simp [h1]
    have hc2 : ¬ (tag == TAG_SET_LOCKUP) = true := by simp [h2]
    have hc3 : (tag == TAG_REPLACE_KEY) = true := by simp [h3]
    rw [ite_eq_right hc0, ite_eq_right hc1, ite_eq_right hc2, ite_eq_left hc3] at h
    rw [bind_ok_iff] at h
    obtain ⟨u2, s3, hu2, h⟩ := h
    rw [require_ok_iff] at hu2
    obtain ⟨hlen, hs3⟩ := hu2
    subst s3
    have hlen' : len = 899 := by
      have h1 : len = REPLACE_KEY_LEN := by simpa using hlen
      rw [h1]; decide
    rw [bind_ok_iff] at h
    obtain ⟨index, s4, hidx, h⟩ := h
    rw [loadU8_ok_iff] at hidx
    obtain ⟨hidx, hs4⟩ := hidx
    subst s4
    rw [pure_ok_iff] at h
    obtain ⟨hv, hs'⟩ := h
    have hvtag : v.tag = s.readU8 (p + 0) := by rw [hv]; exact htag
    exact ⟨hs', hlen1', hvtag, Or.inr (Or.inr (Or.inr (Or.inl
      ⟨by rw [hv]; exact h3, hlen', by rw [hv, h3, hidx]⟩)))⟩
  by_cases h4 : tag = 4
  · -- SetThreshold, len = 2
    have hc0 : ¬ (tag == TAG_WITHDRAW) = true := by simp [h0]
    have hc1 : ¬ (tag == TAG_AUTHORIZE_WITHDRAWER) = true := by simp [h1]
    have hc2 : ¬ (tag == TAG_SET_LOCKUP) = true := by simp [h2]
    have hc3 : ¬ (tag == TAG_REPLACE_KEY) = true := by simp [h3]
    have hc4 : (tag == TAG_SET_THRESHOLD) = true := by simp [h4]
    rw [ite_eq_right hc0, ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc3,
      ite_eq_left hc4] at h
    rw [bind_ok_iff] at h
    obtain ⟨u2, s3, hu2, h⟩ := h
    rw [require_ok_iff] at hu2
    obtain ⟨hlen, hs3⟩ := hu2
    subst s3
    have hlen' : len = 2 := by simpa using hlen
    rw [bind_ok_iff] at h
    obtain ⟨threshold, s4, hthr, h⟩ := h
    rw [loadU8_ok_iff] at hthr
    obtain ⟨hthr, hs4⟩ := hthr
    subst s4
    rw [pure_ok_iff] at h
    obtain ⟨hv, hs'⟩ := h
    have hvtag : v.tag = s.readU8 (p + 0) := by rw [hv]; exact htag
    exact ⟨hs', hlen1', hvtag, Or.inr (Or.inr (Or.inr (Or.inr
      ⟨by rw [hv]; exact h4, hlen', by rw [hv, h4, hthr]⟩)))⟩
  · -- Unknown tag: decode fails.
    have hc0 : ¬ (tag == TAG_WITHDRAW) = true := by simp [h0]
    have hc1 : ¬ (tag == TAG_AUTHORIZE_WITHDRAWER) = true := by simp [h1]
    have hc2 : ¬ (tag == TAG_SET_LOCKUP) = true := by simp [h2]
    have hc3 : ¬ (tag == TAG_REPLACE_KEY) = true := by simp [h3]
    have hc4 : ¬ (tag == TAG_SET_THRESHOLD) = true := by simp [h4]
    rw [ite_eq_right hc0, ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc3,
      ite_eq_right hc4, fail_ok_iff] at h
    exact h.elim

/-- Tag/length corollary (the draft bounty shape, with the sharp SetLockup
    bounds `36 ≤ len ≤ 84`; in particular `33 ≤ len ≤ 84`). -/
theorem decode_ok_lengths {p len : UInt64} {v : ActionView} {s s' : SvmState}
    (h : decode p len s = .ok v s') :
    (v.tag = 0 ∧ len = 73) ∨ (v.tag = 1 ∧ len = 65) ∨
    (v.tag = 2 ∧ 36 ≤ len ∧ len ≤ 84) ∨ (v.tag = 3 ∧ len = 899) ∨
    (v.tag = 4 ∧ len = 2) := by
  obtain ⟨-, -, -, hcase⟩ := decode_ok h
  rcases hcase with ⟨ht, hl, -⟩ | ⟨ht, hl, -⟩ | ⟨ht, -, -, -, -, -, -, -, -, h36, h84, -⟩ |
    ⟨ht, hl, -⟩ | ⟨ht, hl, -⟩
  · exact Or.inl ⟨ht, hl⟩
  · exact Or.inr (Or.inl ⟨ht, hl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨ht, h36, h84⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, hl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ht, hl⟩)))

/-- Contrapositive form: no other length is accepted at all. SetLockup lengths
    are exactly `36, 44, 52, 68, 76, 84` (from the offset relations in
    `decode_ok`), so the full accepted-length set is
    `{2, 36, 44, 52, 65, 68, 73, 76, 84, 899}`. -/
theorem decode_ne_ok_of_len_ne {p len : UInt64} {v : ActionView} {s s' : SvmState}
    (h2 : len ≠ 2) (h36 : len ≠ 36) (h44 : len ≠ 44) (h52 : len ≠ 52)
    (h65 : len ≠ 65) (h68 : len ≠ 68) (h73 : len ≠ 73) (h76 : len ≠ 76)
    (h84 : len ≠ 84) (h899 : len ≠ 899) :
    decode p len s ≠ .ok v s' := by
  intro h
  obtain ⟨-, -, -, hcase⟩ := decode_ok h
  rcases hcase with ⟨-, hl, -⟩ | ⟨-, hl, -⟩ |
    ⟨-, o1, o2, -, -, -, hr1, hr2, hr3, -⟩ | ⟨-, hl, -⟩ | ⟨-, hl, -⟩
  · exact h73 hl
  · exact h65 hl
  · rcases hr1 with hr1 | hr1 <;> rcases hr2 with hr2 | hr2 <;>
      rcases hr3 with hr3 | hr3 <;>
      first
        | exact h36 (by rw [hr3.2, hr2.2, hr1.2]; decide)
        | exact h44 (by rw [hr3.2, hr2.2, hr1.2]; decide)
        | exact h52 (by rw [hr3.2, hr2.2, hr1.2]; decide)
        | exact h68 (by rw [hr3.2, hr2.2, hr1.2]; decide)
        | exact h76 (by rw [hr3.2, hr2.2, hr1.2]; decide)
        | exact h84 (by rw [hr3.2, hr2.2, hr1.2]; decide)
  · exact h899 hl
  · exact h2 hl

end LeanBunker.Action

open LeanSVM in
theorem LeanBunker.Action.decode_ok_exact_layout (p len : UInt64) (s s' : SvmState)
    (a : LeanBunker.ActionView) (h : LeanBunker.Action.decode p len s = .ok a s') :
    (a.tag = 0 ∧ len = 73) ∨ (a.tag = 1 ∧ len = 65) ∨
    (a.tag = 2 ∧
      s.readU8 (p + 33) = (if a.hasUnixTs then 1 else 0) ∧
      s.readU8 (p + 34 + (if a.hasUnixTs then 8 else 0)) = (if a.hasEpoch then 1 else 0) ∧
      s.readU8 (p + 35 + (if a.hasUnixTs then 8 else 0) + (if a.hasEpoch then 8 else 0)) =
        (if a.hasCustodian then 1 else 0) ∧
      len = 36 + (if a.hasUnixTs then 8 else 0) + (if a.hasEpoch then 8 else 0) +
        (if a.hasCustodian then 32 else 0)) ∨
    (a.tag = 3 ∧ len = 899) ∨ (a.tag = 4 ∧ len = 2) := by
  obtain ⟨-, -, -, hcase⟩ := LeanBunker.Action.decode_ok h
  rcases hcase with ⟨ht, hl, -⟩ | ⟨ht, hl, -⟩ |
    ⟨ht, o1, o2, hf1, hf2, hf3, hr1, hr2, hr3, -, -, -, hU, -, hE, -, hC,
      -, -, -, -, -, -⟩ | ⟨ht, hl, -⟩ | ⟨ht, hl, -⟩
  · exact Or.inl ⟨ht, hl⟩
  · exact Or.inr (Or.inl ⟨ht, hl⟩)
  · have hUb : a.hasUnixTs = decide (s.readU8 (p + 33) = 1) := by
      cases hb : a.hasUnixTs <;> simp_all
    have hEb : a.hasEpoch = decide (s.readU8 (p + o1) = 1) := by
      cases hb : a.hasEpoch <;> simp_all
    have hCb : a.hasCustodian = decide (s.readU8 (p + o2) = 1) := by
      cases hb : a.hasCustodian <;> simp_all
    refine Or.inr (Or.inr (Or.inl ⟨ht, ?_, ?_, ?_, ?_⟩)) <;>
      rcases hr1 with ⟨hf1', ho1⟩ | ⟨hf1', ho1⟩ <;>
      rcases hr2 with ⟨hf2', ho2⟩ | ⟨hf2', ho2⟩ <;>
      rcases hr3 with ⟨hf3', hlen⟩ | ⟨hf3', hlen⟩ <;>
      simp_all <;> simp only [UInt64.add_assoc] <;>
      first | exact hf2' | exact hf3'
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, hl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ht, hl⟩)))
