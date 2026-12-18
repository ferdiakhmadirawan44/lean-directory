import SplStakePoolCore

open Aeneas Aeneas.Std Aeneas.Std.WP Result

theorem checked_mul_iff {ty} (x y : UScalar ty) (o : Option (UScalar ty)) :
    core.num.checked_mul_UScalar x y = o ↔
    match o with | some z => x.val * y.val ≤ UScalar.max ty ∧ z.val = x.val * y.val | none => UScalar.max ty < x.val * y.val := by
  have := core.num.checked_mul_UScalar_bv_spec x y
  cases h : core.num.checked_mul_UScalar x y <;> cases o <;> simp only [h] at this <;>
    simp only [reduceCtorEq, false_iff, Option.some.injEq] <;> scalar_tac

theorem checked_div_iff {ty} (x y : UScalar ty) (o : Option (UScalar ty)) :
    core.num.checked_div_UScalar x y = o ↔
    match o with | some z => 0 < y.val ∧ z.val = x.val / y.val | none => y.val = 0 := by
  have := core.num.checked_div_UScalar_bv_spec x y
  cases h : core.num.checked_div_UScalar x y <;> cases o <;> simp only [h] at this <;>
    simp only [reduceCtorEq, false_iff, Option.some.injEq] <;> scalar_tac

theorem spl_stake_pool_core.state.StakePool.deposit_then_withdraw_no_profit
    (pool pool' : spl_stake_pool_core.state.StakePool) (lamports tokens out : Aeneas.Std.U64)
    (hempty : pool.pool_token_supply.val = 0 → pool.total_lamports.val = 0)
    (hdeposit : spl_stake_pool_core.state.StakePool.calc_pool_tokens_for_deposit pool lamports =
      Aeneas.Std.Result.ok (some tokens))
    (hlamports : pool'.total_lamports.val = pool.total_lamports.val + lamports.val)
    (hsupply : pool'.pool_token_supply.val = pool.pool_token_supply.val + tokens.val)
    (hwithdraw : spl_stake_pool_core.state.StakePool.calc_lamports_withdraw_amount pool' tokens =
      Aeneas.Std.Result.ok (some out)) :
    out.val ≤ lamports.val := by
  have hlam2 : pool'.total_lamports.val ≤ pool.total_lamports.val + lamports.val := le_of_eq hlamports
  have hsup2 : pool'.pool_token_supply.val ≤ pool.pool_token_supply.val + tokens.val := le_of_eq hsupply
  have hempty2 := hempty
  revert hlam2 hsup2 hempty2
  simp only [spl_stake_pool_core.state.StakePool.calc_pool_tokens_for_deposit,
    spl_stake_pool_core.state.StakePool.calc_lamports_withdraw_amount,
    Aeneas.Std.U128.checked_mul, Aeneas.Std.U128.checked_div, lift, bind_ok] at hdeposit hwithdraw
  iterate 16 all_goals
    (try split_ifs at hdeposit hwithdraw)
    <;> (try split at hdeposit)
    <;> (try split at hwithdraw)
    <;> (try simp [checked_mul_iff, checked_div_iff,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
      U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from, core.num.tryFromUScalar,
      UScalar.cast_val_mod_pow_greater_numBits_eq, Aeneas.Std.UScalarTy.U64_numBits_eq,
      Aeneas.Std.UScalarTy.U128_numBits_eq] at hdeposit hwithdraw)
  all_goals (try simp_all [core.result.Result.ok, UScalar.cast_val_eq, Aeneas.Std.UScalar.max_UScalarTy_U64_eq,
    Aeneas.Std.UScalarTy.U64_numBits_eq])
  all_goals (try have hw := congrArg (fun x : U64 => x.val) hwithdraw)
  all_goals (try have hd := congrArg (fun x : U64 => x.val) hdeposit)
  all_goals (try simp only [UScalar.cast_val_eq, Aeneas.Std.UScalarTy.U64_numBits_eq,
    UScalar.ofNatCore_val_eq] at hw hd)
  all_goals (try omega)
  all_goals (try simp_all [checked_mul_iff, checked_div_iff,
    UScalar.cast_val_mod_pow_greater_numBits_eq, Aeneas.Std.UScalarTy.U64_numBits_eq,
    Aeneas.Std.UScalarTy.U128_numBits_eq])
  all_goals
    have h1 := Nat.div_mul_le_self (↑lamports * ↑pool.pool_token_supply) ↑pool.total_lamports
    have h2 := Nat.div_mul_le_self (↑tokens * (↑pool.total_lamports + ↑lamports))
      (↑pool.pool_token_supply + ↑tokens)
    have h3 := Nat.div_mul_le_self (↑tokens * ↑tokens) (↑pool.pool_token_supply + ↑tokens)
    simp only [U64.max_eq] at *
    first
      | have hq : tokens.val * tokens.val / (pool.pool_token_supply.val + tokens.val) = out.val := by omega
      | have hq : tokens.val * (pool.total_lamports.val + lamports.val) /
          (pool.pool_token_supply.val + tokens.val) = out.val := by omega
    try have ht : lamports.val * pool.pool_token_supply.val / pool.total_lamports.val = tokens.val := by omega
    try have hlt : lamports.val = tokens.val := by rw [hdeposit]
    have key : out.val * (pool.pool_token_supply.val + tokens.val) ≤
        lamports.val * (pool.pool_token_supply.val + tokens.val) := by
      have h4 : tokens.val * tokens.val ≤
          tokens.val * (pool.pool_token_supply.val + tokens.val) :=
        Nat.mul_le_mul_left _ (by omega)
      nlinarith [h1, h2, h3, hq, h4]
    have hpos : 0 < pool.pool_token_supply.val + tokens.val := by omega
    have hle := Nat.le_of_mul_le_mul_right key hpos
    omega
