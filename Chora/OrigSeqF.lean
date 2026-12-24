/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigSeqBaseF

/-!
# Original sequence codes at the combinator barrier

The public sequence relations for validity, element extraction, and singleton
codes.  Concatenation is defined separately in `OrigSeqConcatF`.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

noncomputable def origSeqElemR.{u} : ChoraRel3.{u}
    (fun c k v : ℕ => v = (c + 1).factorization (nthPrime (k + 1))) where
  form c k v := relExNatF (andF
    (nthSuccR.{u}.form (liftTerm 1 k) (var 0))
    (padicSuccR.{u}.form (liftTerm 1 c) (liftTerm 1 v) (var 0)))
  ws {d} {c} {k} {v} hc hk hv := relExNatF_wellScoped
    (andF_wellScoped
      (nthSuccR.{u}.ws (wellScoped_liftTerm 1 hk) (wellScoped_var (d := d + 1) (by omega)))
      (padicSuccR.{u}.ws (wellScoped_liftTerm 1 hc) (wellScoped_liftTerm 1 hv)
        (wellScoped_var (d := d + 1) (by omega))))
  noTr c k v := relExNatF_noTr _ (andF_noTr (nthSuccR.{u}.noTr _ _) (padicSuccR.{u}.noTr _ _ _))
  C := nthSuccR.{u}.C * 1000 + padicSuccR.{u}.C * 1000
  K := nthSuccR.{u}.K * 1000 + padicSuccR.{u}.K * 1000 + 1000000000
  len c k v := by
    have h1 := nthSuccR.{u}.len (liftTerm 1 k) (var 0)
    have h2 := padicSuccR.{u}.len (liftTerm 1 c) (liftTerm 1 v) (var 0)
    have hc := liftTerm_len_le 1 c
    have hk := liftTerm_len_le 1 k
    have hv := liftTerm_len_le 1 v
    have hz := var_len 0
    have hc0 := one_le_encodeChoraTerm_len c
    have hk0 := one_le_encodeChoraTerm_len k
    have hv0 := one_le_encodeChoraTerm_len v
    have h3 := relExNatF_len_le (andF (nthSuccR.{u}.form (liftTerm 1 k) (var 0))
      (padicSuccR.{u}.form (liftTerm 1 c) (liftTerm 1 v) (var 0)))
    rw [andF_len] at h3
    nlinarith [h1, h2, h3, hc, hk, hv, hz, hc0, hk0, hv0]
  eval M tr {d} c k v hc hk hv x env cv kv vv hcv hkv hvv := by
    let body : ChoraFormula := andF (nthSuccR.{u}.form (liftTerm 1 k) (var 0))
      (padicSuccR.{u}.form (liftTerm 1 c) (liftTerm 1 v) (var 0))
    have hbodyws : WellScopedChora (d + 1) 0 body = true :=
      andF_wellScoped
        (nthSuccR.{u}.ws (wellScoped_liftTerm 1 hk) (wellScoped_var (d := d + 1) (by omega)))
        (padicSuccR.{u}.ws (wellScoped_liftTerm 1 hc) (wellScoped_liftTerm 1 hv)
          (wellScoped_var (d := d + 1) (by omega)))
    have hform : WellScopedChora d 0 (relExNatF body) = true := relExNatF_wellScoped hbodyws
    rw [relExNatF_eval_auto M tr body hform x env Fin.elim0]
    constructor
    · rintro ⟨p, hp⟩
      rw [andF_eval] at hp
      have hk1 : ChoraEvalTerm M (liftTerm 1 k) (wellScoped_liftTerm 1 hk) x
          (choraPushEnv (baseObj M (M.natEmbed p)) env) = baseObj M (M.natEmbed kv) := by
        rw [eval_lift1 M k (wellScoped_liftTerm 1 hk) (baseObj M (M.natEmbed p)) x env hk, hkv]
      have hc1 : ChoraEvalTerm M (liftTerm 1 c) (wellScoped_liftTerm 1 hc) x
          (choraPushEnv (baseObj M (M.natEmbed p)) env) = baseObj M (M.natEmbed cv) := by
        rw [eval_lift1 M c (wellScoped_liftTerm 1 hc) (baseObj M (M.natEmbed p)) x env hc, hcv]
      have hv1 : ChoraEvalTerm M (liftTerm 1 v) (wellScoped_liftTerm 1 hv) x
          (choraPushEnv (baseObj M (M.natEmbed p)) env) = baseObj M (M.natEmbed vv) := by
        rw [eval_lift1 M v (wellScoped_liftTerm 1 hv) (baseObj M (M.natEmbed p)) x env hv, hvv]
      have hp0 : ChoraEvalTerm M (var 0) (wellScoped_var (d := d + 1) (by omega)) x
          (choraPushEnv (baseObj M (M.natEmbed p)) env) = baseObj M (M.natEmbed p) :=
        choraEvalTerm_var_zero M (baseObj M (M.natEmbed p)) x env _
      have hns := (nthSuccR.{u}.eval_cd M tr (liftTerm 1 k) (var 0)
        (wellScoped_liftTerm 1 hk) (wellScoped_var (d := d + 1) (by omega)) x
        (choraPushEnv (baseObj M (M.natEmbed p)) env) Fin.elim0 kv p hk1 hp0).1 hp.1
      have hpad := (padicSuccR.{u}.eval_cd M tr (liftTerm 1 c) (liftTerm 1 v) (var 0)
        (wellScoped_liftTerm 1 hc) (wellScoped_liftTerm 1 hv)
        (wellScoped_var (d := d + 1) (by omega)) x (choraPushEnv (baseObj M (M.natEmbed p)) env)
        Fin.elim0 cv vv p hc1 hv1 hp0).1 hp.2
      rcases hpad with ⟨m, hm, _, _, hfac⟩
      rw [hns, hm] at hfac
      exact hfac
    · intro hfac
      refine ⟨nthPrime (kv + 1), ?_⟩
      rw [andF_eval]
      have hk1 : ChoraEvalTerm M (liftTerm 1 k) (wellScoped_liftTerm 1 hk) x
          (choraPushEnv (baseObj M (M.natEmbed (nthPrime (kv + 1)))) env) =
          baseObj M (M.natEmbed kv) := by
        rw [eval_lift1 M k (wellScoped_liftTerm 1 hk)
          (baseObj M (M.natEmbed (nthPrime (kv + 1)))) x env hk, hkv]
      have hc1 : ChoraEvalTerm M (liftTerm 1 c) (wellScoped_liftTerm 1 hc) x
          (choraPushEnv (baseObj M (M.natEmbed (nthPrime (kv + 1)))) env) =
          baseObj M (M.natEmbed cv) := by
        rw [eval_lift1 M c (wellScoped_liftTerm 1 hc)
          (baseObj M (M.natEmbed (nthPrime (kv + 1)))) x env hc, hcv]
      have hv1 : ChoraEvalTerm M (liftTerm 1 v) (wellScoped_liftTerm 1 hv) x
          (choraPushEnv (baseObj M (M.natEmbed (nthPrime (kv + 1)))) env) =
          baseObj M (M.natEmbed vv) := by
        rw [eval_lift1 M v (wellScoped_liftTerm 1 hv)
          (baseObj M (M.natEmbed (nthPrime (kv + 1)))) x env hv, hvv]
      have hp0 : ChoraEvalTerm M (var 0) (wellScoped_var (d := d + 1) (by omega)) x
          (choraPushEnv (baseObj M (M.natEmbed (nthPrime (kv + 1)))) env) =
          baseObj M (M.natEmbed (nthPrime (kv + 1))) :=
        choraEvalTerm_var_zero M _ x env _
      constructor
      · exact (nthSuccR.{u}.eval_cd M tr (liftTerm 1 k) (var 0)
          (wellScoped_liftTerm 1 hk) (wellScoped_var (d := d + 1) (by omega)) x
          (choraPushEnv (baseObj M (M.natEmbed (nthPrime (kv + 1)))) env) Fin.elim0
          kv (nthPrime (kv + 1)) hk1 hp0).2 rfl
      · exact (padicSuccR.{u}.eval_cd M tr (liftTerm 1 c) (liftTerm 1 v) (var 0)
          (wellScoped_liftTerm 1 hc) (wellScoped_liftTerm 1 hv)
          (wellScoped_var (d := d + 1) (by omega)) x
          (choraPushEnv (baseObj M (M.natEmbed (nthPrime (kv + 1)))) env) Fin.elim0
          cv vv (nthPrime (kv + 1)) hc1 hv1 hp0).2
          ⟨cv + 1, rfl, nthPrime_prime (kv + 1), by omega, hfac⟩

noncomputable abbrev origSeqElemF.{u} := origSeqElemR.{u}

noncomputable def origSeq1R.{u} : ChoraRel2.{u} (fun x c : ℕ => c = origEncode [x]) :=
  rel2Iff (rel2Swap (relComp2 relSucc.{u} (rel2Swap (relComp2 threePowR.{u} doubleR.{u}))))
    (fun x c => by
      constructor
      · rintro ⟨m, hm, p, hp, hmul⟩
        rw [hp] at hmul
        have hx := origEncode_singleton x
        omega
      · intro hc
        refine ⟨c + 1, rfl, 3 ^ x, rfl, ?_⟩
        have hx := origEncode_singleton x
        omega)

noncomputable abbrev origSeq1F.{u} := origSeq1R.{u}
