import AmmMath.TickMath

open AmmMath.TickMath

def q64lit : Nat := 18446744073709551616

def ratioFast (a : Nat) : Nat :=
  let r0 := if a.testBit 0 then 0xfffcb933bd6fb800 else q64lit
  let r1 := if a.testBit 1 then r0 * 0xfff97272373d4000 / q64lit else r0
  let r2 := if a.testBit 2 then r1 * 0xfff2e50f5f657000 / q64lit else r1
  let r3 := if a.testBit 3 then r2 * 0xffe5caca7e10f000 / q64lit else r2
  let r4 := if a.testBit 4 then r3 * 0xffcb9843d60f7000 / q64lit else r3
  let r5 := if a.testBit 5 then r4 * 0xff973b41fa98e800 / q64lit else r4
  let r6 := if a.testBit 6 then r5 * 0xff2ea16466c9b000 / q64lit else r5
  let r7 := if a.testBit 7 then r6 * 0xfe5dee046a9a3800 / q64lit else r6
  let r8 := if a.testBit 8 then r7 * 0xfcbe86c7900bb000 / q64lit else r7
  let r9 := if a.testBit 9 then r8 * 0xf987a7253ac65800 / q64lit else r8
  let r10 := if a.testBit 10 then r9 * 0xf3392b0822bb6000 / q64lit else r9
  let r11 := if a.testBit 11 then r10 * 0xe7159475a2caf000 / q64lit else r10
  let r12 := if a.testBit 12 then r11 * 0xd097f3bdfd2f2000 / q64lit else r11
  let r13 := if a.testBit 13 then r12 * 0xa9f746462d9f8000 / q64lit else r12
  let r14 := if a.testBit 14 then r13 * 0x70d869a156f31c00 / q64lit else r13
  let r15 := if a.testBit 15 then r14 * 0x31be135f97ed3200 / q64lit else r14
  let r16 := if a.testBit 16 then r15 * 0x9aa508b5b85a500 / q64lit else r15
  let r17 := if a.testBit 17 then r16 * 0x5d6af8dedc582c / q64lit else r16
  let r18 := if a.testBit 18 then r17 * 0x2216e584f5fa / q64lit else r17
  r18

theorem ratioFast_eq (a : Nat) : ratioFast a = ratioAtAbsTick a := rfl

def u128lit : Nat := 340282366920938463463374607431768211455

theorem u128lit_eq : u128lit = U128_MAX := rfl

def goCheck : Nat -> Nat -> Nat -> Bool
  | 0, _, _ => true
  | fuel + 1, a, prev =>
    let cur := ratioFast (a + 1)
    if cur < prev && u128lit / prev < u128lit / cur then
      goCheck fuel (a + 1) cur
    else
      false

theorem goCheck_spec : ∀ (fuel a : Nat),
    goCheck fuel a (ratioFast a) = true ->
    ∀ j : Nat, j < fuel ->
      ratioFast (a + j + 1) < ratioFast (a + j) ∧
      u128lit / ratioFast (a + j) < u128lit / ratioFast (a + j + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro a _ j hj
    omega
  | succ fuel ih =>
    intro a h j hj
    simp only [goCheck] at h
    by_cases hc : (ratioFast (a + 1) < ratioFast a &&
        u128lit / ratioFast a < u128lit / ratioFast (a + 1)) = true
    · rw [ite_eq_left hc] at h
      cases j with
      | zero =>
        simp only [Nat.add_zero] 
        have hc2 := hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
        exact hc2
      | succ j =>
        have h' := ih (a + 1) h j (by omega)
        have e1 : a + (j + 1) = a + 1 + j := by omega
        rw [e1]
        exact h'
    · rw [ite_eq_right hc] at h
      exact absurd h (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem goCheck_true : goCheck 443636 0 (ratioFast 0) = true := by
  decide +kernel

theorem step_spec (j : Nat) (hj : j < 443636) :
    ratioFast (j + 1) < ratioFast j ∧
    u128lit / ratioFast j < u128lit / ratioFast (j + 1) := by
  have h := goCheck_spec 443636 0 goCheck_true j hj
  simpa using h

theorem sqrt_succ (t : Int) (hlo : -443636 ≤ t) (hhi : t < 443636) :
    sqrtPriceAtTick t < sqrtPriceAtTick (t + 1) := by
  by_cases ht : t < 0
  · have h1 : ¬ (0 < t) := by omega
    have h2 : ¬ (0 < t + 1) := by omega
    unfold sqrtPriceAtTick
    rw [ite_eq_right h1, ite_eq_right h2, <- ratioFast_eq, <- ratioFast_eq]
    have ha : t.natAbs = (t + 1).natAbs + 1 := by omega
    have hj : (t + 1).natAbs < 443636 := by omega
    have h := (step_spec (t + 1).natAbs hj).1
    rw [ha]
    exact h
  · by_cases ht0 : t = 0
    · subst ht0
      decide
    · have hpos : 0 < t := by omega
      have h1 : (0 < t) := hpos
      have h2 : (0 < t + 1) := by omega
      unfold sqrtPriceAtTick
      rw [ite_eq_left h1, ite_eq_left h2, <- ratioFast_eq, <- ratioFast_eq, <- u128lit_eq]
      have ha : (t + 1).natAbs = t.natAbs + 1 := by omega
      have hj : t.natAbs < 443636 := by omega
      have h := (step_spec t.natAbs hj).2
      rw [ha]
      exact h

theorem strict_of_succ : ∀ (d : Nat) (t : Int),
    -443636 ≤ t -> t + d + 1 ≤ 443636 ->
    sqrtPriceAtTick t < sqrtPriceAtTick (t + d + 1) := by
  intro d
  induction d with
  | zero =>
    intro t hlo hhi
    have e : t + ((0 : Nat) : Int) + 1 = t + 1 := by omega
    rw [e]
    exact sqrt_succ t hlo (by omega)
  | succ d ih =>
    intro t hlo hhi
    have h1 : sqrtPriceAtTick t < sqrtPriceAtTick (t + d + 1) :=
      ih t hlo (by omega)
    have h2 : sqrtPriceAtTick (t + d + 1) < sqrtPriceAtTick (t + ((d + 1 : Nat) : Int) + 1) := by
      have h := sqrt_succ (t + d + 1) (by omega) (by omega)
      have e : t + d + 1 + 1 = t + ((d + 1 : Nat) : Int) + 1 := by omega
      rw [e] at h
      exact h
    exact Nat.lt_trans h1 h2

open AmmMath.TickMath in
theorem AmmMath.TickMath.sqrtPriceAtTick_strictMono (t t' : Int)
    (hlo : MIN_TICK ≤ t) (hlt : t < t') (hhi : t' ≤ MAX_TICK) :
    sqrtPriceAtTick t < sqrtPriceAtTick t' := by
  unfold MIN_TICK at hlo
  unfold MAX_TICK at hhi
  obtain ⟨d, hd⟩ : ∃ d : Nat, t' = t + d + 1 := ⟨(t' - t - 1).toNat, by omega⟩
  subst hd
  exact strict_of_succ d t hlo hhi
