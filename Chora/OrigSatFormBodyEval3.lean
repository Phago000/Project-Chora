/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigSatFormBodyEval
/-!
# Semantic evaluation of the code-shape extensions of the formula clauses
Using the `stdNatF`-guarded code-shape formulas of `OrigSatFormCodeF`, the
antecedent extensions of the membership, implication, negation, relation and
existential clauses evaluate to the semantic predicates `FormBinCode`,
`FormNegCode`, `FormRelCode` and `FormExCode`.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
set_option linter.unusedVariables false
@[expose] public section
universe u
private theorem origEncode_singleton_inj {x : ℕ} {A : List ℕ}
    (h : origEncode [x] = origEncode A) : A = [x] := (origEncode_injective h).symm

private theorem formCodeSymAt_eval {R : ℕ → Prop} (r : ChoraRel1.{u} R) (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ} (c : ChoraTerm)
    (hc : WellScopedChoraTerm d c = true)
    (h : WellScopedChora d cd (origSyntaxSymAtF.{u} r c) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) (cv : ℕ)
    (hce : ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed cv)) :
    ChoraEvalWith M trPred (origSyntaxSymAtF.{u} r c) h x env cEnv ↔
      FormSymCode R cv := by
  rw [choraEvalWith_cd_drop M trPred _ (origSyntaxSymAtF_wellScoped r hc) h x env cEnv]
  exact origSyntaxSymAtF_eval_nat r M trPred c hc (origSyntaxSymAtF_wellScoped r hc) x env
    Fin.elim0 cv hce

private theorem formCodeBinF_eval {Rpre Rmid Rpost : ℕ → Prop}
    (rpre : ChoraRel1.{u} Rpre) (rmid : ChoraRel1.{u} Rmid) (rpost : ChoraRel1.{u} Rpost)
    (M : UniverseModel.{u}) (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d cd : ℕ} (p q code : ChoraTerm)
    (hp : WellScopedChoraTerm d p = true) (hq : WellScopedChoraTerm d q = true)
    (hcode : WellScopedChoraTerm d code = true)
    (h : WellScopedChora d cd (origCodeBinF.{u} rpre rmid rpost p q code) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) (pv qv cv : ℕ)
    (hpe : ChoraEvalTerm M p hp x env = baseObj M (M.natEmbed pv))
    (hqe : ChoraEvalTerm M q hq x env = baseObj M (M.natEmbed qv))
    (hce : ChoraEvalTerm M code hcode x env = baseObj M (M.natEmbed cv)) :
    ChoraEvalWith M trPred (origCodeBinF.{u} rpre rmid rpost p q code) h x env cEnv ↔
      FormBinCode Rpre Rmid Rpost pv qv cv := by
  have h0 := origCodeBinF_wellScoped rpre rmid rpost hp hq hcode
  rw [choraEvalWith_cd_drop M trPred _ h0 h x env cEnv]
  unfold origCodeBinF origCodeBinTailF at h0 ⊢
  have hb := wf_existsF_body h0
  have hb2 := wf_existsF_body hb
  have hstd1W := wf_andF_left hb2
  have hr1 := wf_andF_right hb2
  have hstd0W := wf_andF_left hr1
  have hr2 := wf_andF_right hr1
  have hsym1W := wf_andF_left hr2
  have hr3 := wf_andF_right hr2
  have hsym0W := wf_andF_left hr3
  have htailW := wf_andF_right hr3
  have hvar1 : WellScopedChoraTerm (d + 2) (var 1) = true := wellScoped_var (d := d + 2) (k := 1) (by omega)
  have hvar0 : WellScopedChoraTerm (d + 2) (var 0) = true := wellScoped_var (d := d + 2) (by omega)
  have hl2p : WellScopedChoraTerm (d + 2) (liftTerm 2 p) = true := wellScoped_liftTerm 2 hp
  have hl2q : WellScopedChoraTerm (d + 2) (liftTerm 2 q) = true := wellScoped_liftTerm 2 hq
  have hl2c : WellScopedChoraTerm (d + 2) (liftTerm 2 code) = true := wellScoped_liftTerm 2 hcode
  rw [existsF_eval_canon M trPred _ h0 hb x env Fin.elim0]
  constructor
  · rintro ⟨y1, hy1⟩
    rw [existsF_eval_canon M trPred _ hb hb2 x (choraPushEnv y1 env) Fin.elim0] at hy1
    rcases hy1 with ⟨y0, hy0⟩
    let env2 : Fin (d + 2) → HigherObj M.Carrier := choraPushEnv y0 (choraPushEnv y1 env)
    have henv2 : env2 = choraPushEnv y0 (choraPushEnv y1 env) := rfl
    rw [← henv2] at hy0
    rw [andF_eval_canon M trPred _ _ hb2 hstd1W hr1 x env2 Fin.elim0] at hy0
    rcases hy0 with ⟨hstd1E, hr1E⟩
    rw [andF_eval_canon M trPred _ _ hr1 hstd0W hr2 x env2 Fin.elim0] at hr1E
    rcases hr1E with ⟨hstd0E, hr2E⟩
    rw [andF_eval_canon M trPred _ _ hr2 hsym1W hr3 x env2 Fin.elim0] at hr2E
    rcases hr2E with ⟨hsym1E, hr3E⟩
    rw [andF_eval_canon M trPred _ _ hr3 hsym0W htailW x env2 Fin.elim0] at hr3E
    rcases hr3E with ⟨hsym0E, htailE⟩
    have hvar1e : ChoraEvalTerm M (var 1) hvar1 x env2 = y1 := by
      dsimp only [env2]
      rw [choraEvalTerm_var_succ_auto M y0 x (choraPushEnv y1 env) hvar1]
      exact choraEvalTerm_var_zero M y1 x env _
    have hvar0e : ChoraEvalTerm M (var 0) hvar0 x env2 = y0 :=
      choraEvalTerm_var_zero M y0 x _ hvar0
    rcases (stdNatF_eval M trPred (var 1) hstd1W hvar1 x env2 Fin.elim0).1 hstd1E with
      ⟨n1, hn1⟩
    have hy1 : y1 = baseObj M (M.natEmbed n1) := by rw [← hvar1e]; exact hn1
    rcases (stdNatF_eval M trPred (var 0) hstd0W hvar0 x env2 Fin.elim0).1 hstd0E with
      ⟨n0, hn0⟩
    have hy0 : y0 = baseObj M (M.natEmbed n0) := by rw [← hvar0e]; exact hn0
    have hs1 := (formCodeSymAt_eval rpre M trPred (var 1) hvar1 hsym1W x env2 Fin.elim0
      n1 (by rw [hvar1e]; exact hy1)).1 hsym1E
    rcases hs1 with ⟨s1, hs1R, hs1v⟩
    have hs0 := (formCodeSymAt_eval rmid M trPred (var 0) hvar0 hsym0W x env2 Fin.elim0
      n0 (by rw [hvar0e]; exact hy0)).1 hsym0E
    rcases hs0 with ⟨s0, hs0R, hs0v⟩
    have htb := wf_existsF_body htailW
    have htstdW := wf_andF_left htb
    have htrest := wf_andF_right htb
    have htsymW := wf_andF_left htrest
    have htcatW := wf_andF_right htrest
    rw [existsF_eval_canon M trPred _ htailW htb x env2 Fin.elim0] at htailE
    rcases htailE with ⟨z, hzE0⟩
    let env3 : Fin (d + 3) → HigherObj M.Carrier := choraPushEnv z env2
    have henv3 : env3 = choraPushEnv z env2 := rfl
    rw [← henv3] at hzE0
    rw [andF_eval_canon M trPred _ _ htb htstdW htrest x env3 Fin.elim0] at hzE0
    rcases hzE0 with ⟨htstdE, htrestE⟩
    rw [andF_eval_canon M trPred _ _ htrest htsymW htcatW x env3 Fin.elim0] at htrestE
    rcases htrestE with ⟨htsymE, htcatE⟩
    have hvar0_3 : WellScopedChoraTerm (d + 3) (var 0) = true := wellScoped_var (d := d + 3) (by omega)
    have hvar0e3 : ChoraEvalTerm M (var 0) hvar0_3 x env3 = z :=
      choraEvalTerm_var_zero M z x _ hvar0_3
    rcases (stdNatF_eval M trPred (var 0) htstdW hvar0_3 x env3 Fin.elim0).1 htstdE with
      ⟨nz, hnz⟩
    have hzEq : z = baseObj M (M.natEmbed nz) := by rw [← hvar0e3]; exact hnz
    have hs3 := (formCodeSymAt_eval rpost M trPred (var 0) hvar0_3 htsymW x env3 Fin.elim0
      nz (by rw [hvar0e3]; exact hzEq)).1 htsymE
    rcases hs3 with ⟨s3, hs3R, hs3v⟩
    have hla : WellScopedChoraTerm (d + 3) (liftTerm 1 (var 1)) = true := wellScoped_liftTerm 1 hvar1
    have hlb : WellScopedChoraTerm (d + 3) (liftTerm 1 (liftTerm 2 p)) = true := wellScoped_liftTerm 1 hl2p
    have hlc : WellScopedChoraTerm (d + 3) (liftTerm 1 (var 0)) = true := wellScoped_liftTerm 1 hvar0
    have hld : WellScopedChoraTerm (d + 3) (liftTerm 1 (liftTerm 2 q)) = true := wellScoped_liftTerm 1 hl2q
    have hle : WellScopedChoraTerm (d + 3) (liftTerm 1 (liftTerm 2 code)) = true := wellScoped_liftTerm 1 hl2c
    have hlaE : ChoraEvalTerm M (liftTerm 1 (var 1)) hla x env3 = baseObj M (M.natEmbed n1) := by
      dsimp only [env3]
      rw [eval_lift1 M (var 1) hla z x env2 hvar1]
      exact hvar1e.symm.trans hy1
    have hlbE : ChoraEvalTerm M (liftTerm 1 (liftTerm 2 p)) hlb x env3 = baseObj M (M.natEmbed pv) := by
      dsimp only [env3]
      rw [eval_lift1 M (liftTerm 2 p) hlb z x env2 hl2p]
      dsimp only [env2]
      rw [eval_lift2 M p hl2p y0 y1 x env hp, hpe]
    have hlcE : ChoraEvalTerm M (liftTerm 1 (var 0)) hlc x env3 = baseObj M (M.natEmbed n0) := by
      dsimp only [env3]
      rw [eval_lift1 M (var 0) hlc z x env2 hvar0]
      exact hvar0e.symm.trans hy0
    have hldE : ChoraEvalTerm M (liftTerm 1 (liftTerm 2 q)) hld x env3 = baseObj M (M.natEmbed qv) := by
      dsimp only [env3]
      rw [eval_lift1 M (liftTerm 2 q) hld z x env2 hl2q]
      dsimp only [env2]
      rw [eval_lift2 M q hl2q y0 y1 x env hq, hqe]
    have hleE : ChoraEvalTerm M (liftTerm 1 (liftTerm 2 code)) hle x env3 = baseObj M (M.natEmbed cv) := by
      dsimp only [env3]
      rw [eval_lift1 M (liftTerm 2 code) hle z x env2 hl2c]
      dsimp only [env2]
      rw [eval_lift2 M code hl2c y0 y1 x env hcode, hce]
    have hcatR := (origSyntaxCat5F_eval_gen M trPred (liftTerm 1 (var 1))
      (liftTerm 1 (liftTerm 2 p)) (liftTerm 1 (var 0)) (liftTerm 1 (liftTerm 2 q))
      (var 0) (liftTerm 1 (liftTerm 2 code))
      hla hlb hlc hld hvar0_3 hle htcatW x env3 Fin.elim0
      n1 pv n0 qv nz cv hlaE hlbE hlcE hldE
      (by rw [hvar0e3]; exact hzEq) hleE).1 htcatE
    rcases hcatR with ⟨A, B, C, D, E, hA, hB, hC, hD, hE, hcv⟩
    have hA' : A = [s1] := origEncode_singleton_inj (hs1v.symm.trans hA)
    have hC' : C = [s0] := origEncode_singleton_inj (hs0v.symm.trans hC)
    have hE' : E = [s3] := origEncode_singleton_inj (hs3v.symm.trans hE)
    subst hA'; subst hC'; subst hE'
    exact ⟨s1, s0, s3, hs1R, hs0R, hs3R, B, D, hB, hD, hcv⟩
  · rintro ⟨s1, s0, s3, hs1R, hs0R, hs3R, P, Q, hP, hQ, hcv⟩
    let y1 : HigherObj M.Carrier := baseObj M (M.natEmbed (origEncode [s1]))
    let y0 : HigherObj M.Carrier := baseObj M (M.natEmbed (origEncode [s0]))
    let z : HigherObj M.Carrier := baseObj M (M.natEmbed (origEncode [s3]))
    refine ⟨y1, ?_⟩
    rw [existsF_eval_canon M trPred _ hb hb2 x (choraPushEnv y1 env) Fin.elim0]
    refine ⟨y0, ?_⟩
    let env2 : Fin (d + 2) → HigherObj M.Carrier := choraPushEnv y0 (choraPushEnv y1 env)
    have henv2 : env2 = choraPushEnv y0 (choraPushEnv y1 env) := rfl
    have hvar1e2 : ChoraEvalTerm M (var 1) hvar1 x env2 = y1 := by
      dsimp only [env2]
      rw [choraEvalTerm_var_succ_auto M y0 x (choraPushEnv y1 env) hvar1]
      exact choraEvalTerm_var_zero M y1 x env _
    have hvar0e2 : ChoraEvalTerm M (var 0) hvar0 x env2 = y0 :=
      choraEvalTerm_var_zero M y0 x _ hvar0
    change ChoraEvalWith M trPred _ hb2 x env2 Fin.elim0
    rw [andF_eval_canon M trPred _ _ hb2 hstd1W hr1 x env2 Fin.elim0]
    constructor
    · exact (stdNatF_eval M trPred (var 1) hstd1W hvar1 x env2 Fin.elim0).2
        ⟨origEncode [s1], by
          dsimp only [env2, y1]
          rw [choraEvalTerm_var_succ_auto M y0 x (choraPushEnv y1 env) hvar1]
          exact choraEvalTerm_var_zero M y1 x env _⟩
    rw [andF_eval_canon M trPred _ _ hr1 hstd0W hr2 x env2 Fin.elim0]
    constructor
    · exact (stdNatF_eval M trPred (var 0) hstd0W hvar0 x env2 Fin.elim0).2
        ⟨origEncode [s0], choraEvalTerm_var_zero M y0 x _ hvar0⟩
    rw [andF_eval_canon M trPred _ _ hr2 hsym1W hr3 x env2 Fin.elim0]
    constructor
    · exact (formCodeSymAt_eval rpre M trPred (var 1) hvar1 hsym1W x env2 Fin.elim0
        (origEncode [s1]) (by
          dsimp only [env2, y1]
          rw [choraEvalTerm_var_succ_auto M y0 x (choraPushEnv y1 env) hvar1]
          exact choraEvalTerm_var_zero M y1 x env _)).2 ⟨s1, hs1R, rfl⟩
    rw [andF_eval_canon M trPred _ _ hr3 hsym0W htailW x env2 Fin.elim0]
    constructor
    · exact (formCodeSymAt_eval rmid M trPred (var 0) hvar0 hsym0W x env2 Fin.elim0
        (origEncode [s0]) (choraEvalTerm_var_zero M y0 x _ hvar0)).2 ⟨s0, hs0R, rfl⟩
    have htb := wf_existsF_body htailW
    have htstdW := wf_andF_left htb
    have htrest := wf_andF_right htb
    have htsymW := wf_andF_left htrest
    have htcatW := wf_andF_right htrest
    have hvar0_3 : WellScopedChoraTerm (d + 3) (var 0) = true := wellScoped_var (d := d + 3) (by omega)
    rw [existsF_eval_canon M trPred _ htailW htb x env2 Fin.elim0]
    refine ⟨z, ?_⟩
    let env3 : Fin (d + 3) → HigherObj M.Carrier := choraPushEnv z env2
    have henv3 : env3 = choraPushEnv z env2 := rfl
    change ChoraEvalWith M trPred _ htb x env3 Fin.elim0
    rw [andF_eval_canon M trPred _ _ htb htstdW htrest x env3 Fin.elim0]
    constructor
    · exact (stdNatF_eval M trPred (var 0) htstdW hvar0_3 x env3 Fin.elim0).2
        ⟨origEncode [s3], choraEvalTerm_var_zero M z x _ hvar0_3⟩
    rw [andF_eval_canon M trPred _ _ htrest htsymW htcatW x env3 Fin.elim0]
    constructor
    · exact (formCodeSymAt_eval rpost M trPred (var 0) hvar0_3 htsymW x env3 Fin.elim0
        (origEncode [s3]) (choraEvalTerm_var_zero M z x _ hvar0_3)).2 ⟨s3, hs3R, rfl⟩
    · have hla : WellScopedChoraTerm (d + 3) (liftTerm 1 (var 1)) = true := wellScoped_liftTerm 1 hvar1
      have hlb : WellScopedChoraTerm (d + 3) (liftTerm 1 (liftTerm 2 p)) = true := wellScoped_liftTerm 1 hl2p
      have hlc : WellScopedChoraTerm (d + 3) (liftTerm 1 (var 0)) = true := wellScoped_liftTerm 1 hvar0
      have hld : WellScopedChoraTerm (d + 3) (liftTerm 1 (liftTerm 2 q)) = true := wellScoped_liftTerm 1 hl2q
      have hle : WellScopedChoraTerm (d + 3) (liftTerm 1 (liftTerm 2 code)) = true := wellScoped_liftTerm 1 hl2c
      have hlaE : ChoraEvalTerm M (liftTerm 1 (var 1)) hla x env3 = baseObj M (M.natEmbed (origEncode [s1])) := by
        dsimp only [env3]
        rw [eval_lift1 M (var 1) hla z x env2 hvar1]
        dsimp only [env2, y1]
        rw [choraEvalTerm_var_succ_auto M y0 x (choraPushEnv y1 env) hvar1]
        exact choraEvalTerm_var_zero M y1 x env _
      have hlbE : ChoraEvalTerm M (liftTerm 1 (liftTerm 2 p)) hlb x env3 = baseObj M (M.natEmbed pv) := by
        dsimp only [env3]
        rw [eval_lift1 M (liftTerm 2 p) hlb z x env2 hl2p]
        dsimp only [env2]
        rw [eval_lift2 M p hl2p y0 y1 x env hp, hpe]
      have hlcE : ChoraEvalTerm M (liftTerm 1 (var 0)) hlc x env3 = baseObj M (M.natEmbed (origEncode [s0])) := by
        dsimp only [env3]
        rw [eval_lift1 M (var 0) hlc z x env2 hvar0]
        dsimp only [env2]
        exact choraEvalTerm_var_zero M y0 x _ hvar0
      have hldE : ChoraEvalTerm M (liftTerm 1 (liftTerm 2 q)) hld x env3 = baseObj M (M.natEmbed qv) := by
        dsimp only [env3]
        rw [eval_lift1 M (liftTerm 2 q) hld z x env2 hl2q]
        dsimp only [env2]
        rw [eval_lift2 M q hl2q y0 y1 x env hq, hqe]
      have hleE : ChoraEvalTerm M (liftTerm 1 (liftTerm 2 code)) hle x env3 = baseObj M (M.natEmbed cv) := by
        dsimp only [env3]
        rw [eval_lift1 M (liftTerm 2 code) hle z x env2 hl2c]
        dsimp only [env2]
        rw [eval_lift2 M code hl2c y0 y1 x env hcode, hce]
      exact (origSyntaxCat5F_eval_gen M trPred (liftTerm 1 (var 1))
        (liftTerm 1 (liftTerm 2 p)) (liftTerm 1 (var 0)) (liftTerm 1 (liftTerm 2 q))
        (var 0) (liftTerm 1 (liftTerm 2 code))
        hla hlb hlc hld hvar0_3 hle htcatW x env3 Fin.elim0
        (origEncode [s1]) pv (origEncode [s0]) qv (origEncode [s3]) cv
        hlaE hlbE hlcE hldE (choraEvalTerm_var_zero M z x _ hvar0_3) hleE).2
        ⟨[s1], P, [s0], Q, [s3], rfl, hP, rfl, hQ, rfl, hcv⟩

private theorem formCodeInfixF_eval {Rmid : ℕ → Prop} (rmid : ChoraRel1.{u} Rmid)
    (M : UniverseModel.{u}) (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d cd : ℕ} (p q code : ChoraTerm)
    (hp : WellScopedChoraTerm d p = true) (hq : WellScopedChoraTerm d q = true)
    (hcode : WellScopedChoraTerm d code = true)
    (h : WellScopedChora d cd (origCodeInfixF.{u} rmid p q code) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) (pv qv cv : ℕ)
    (hpe : ChoraEvalTerm M p hp x env = baseObj M (M.natEmbed pv))
    (hqe : ChoraEvalTerm M q hq x env = baseObj M (M.natEmbed qv))
    (hce : ChoraEvalTerm M code hcode x env = baseObj M (M.natEmbed cv)) :
    ChoraEvalWith M trPred (origCodeInfixF.{u} rmid p q code) h x env cEnv ↔
      FormInfixCode Rmid pv qv cv := by
  have h0 := origCodeInfixF_wellScoped rmid hp hq hcode
  rw [choraEvalWith_cd_drop M trPred _ h0 h x env cEnv]
  unfold origCodeInfixF at h0 ⊢
  have hb := wf_existsF_body h0
  have hstdW := wf_andF_left hb
  have hr1 := wf_andF_right hb
  have hsymW := wf_andF_left hr1
  have hcatW := wf_andF_right hr1
  have hvar0 : WellScopedChoraTerm (d + 1) (var 0) = true := wellScoped_var (d := d + 1) (by omega)
  have hl1p : WellScopedChoraTerm (d + 1) (liftTerm 1 p) = true := wellScoped_liftTerm 1 hp
  have hl1q : WellScopedChoraTerm (d + 1) (liftTerm 1 q) = true := wellScoped_liftTerm 1 hq
  have hl1c : WellScopedChoraTerm (d + 1) (liftTerm 1 code) = true := wellScoped_liftTerm 1 hcode
  rw [existsF_eval_canon M trPred _ h0 hb x env Fin.elim0]
  constructor
  · rintro ⟨y, hyE⟩
    let env1 : Fin (d + 1) → HigherObj M.Carrier := choraPushEnv y env
    have henv1 : env1 = choraPushEnv y env := rfl
    rw [← henv1] at hyE
    rw [andF_eval_canon M trPred _ _ hb hstdW hr1 x env1 Fin.elim0] at hyE
    rcases hyE with ⟨hstdE, hr1E⟩
    rw [andF_eval_canon M trPred _ _ hr1 hsymW hcatW x env1 Fin.elim0] at hr1E
    rcases hr1E with ⟨hsymE, hcatE⟩
    have hvar0e : ChoraEvalTerm M (var 0) hvar0 x env1 = y :=
      choraEvalTerm_var_zero M y x env hvar0
    rcases (stdNatF_eval M trPred (var 0) hstdW hvar0 x env1 Fin.elim0).1 hstdE with
      ⟨ny, hny⟩
    have hyEq : y = baseObj M (M.natEmbed ny) := by rw [← hvar0e]; exact hny
    have hsm := (formCodeSymAt_eval rmid M trPred (var 0) hvar0 hsymW x env1 Fin.elim0
      ny (by rw [hvar0e]; exact hyEq)).1 hsymE
    rcases hsm with ⟨sm, hsmR, hsmv⟩
    have hlpE : ChoraEvalTerm M (liftTerm 1 p) hl1p x env1 = baseObj M (M.natEmbed pv) := by
      dsimp only [env1]; rw [eval_lift1 M p hl1p y x env hp, hpe]
    have hlqE : ChoraEvalTerm M (liftTerm 1 q) hl1q x env1 = baseObj M (M.natEmbed qv) := by
      dsimp only [env1]; rw [eval_lift1 M q hl1q y x env hq, hqe]
    have hlcE : ChoraEvalTerm M (liftTerm 1 code) hl1c x env1 = baseObj M (M.natEmbed cv) := by
      dsimp only [env1]; rw [eval_lift1 M code hl1c y x env hcode, hce]
    have hcatR := (origSeqConcat3F_eval_nat M trPred (liftTerm 1 p) (var 0)
      (liftTerm 1 q) (liftTerm 1 code) hl1p hvar0 hl1q hl1c hcatW x env1 Fin.elim0
      pv ny qv cv hlpE (by rw [hvar0e]; exact hyEq) hlqE hlcE).1 hcatE
    rcases hcatR with ⟨P, M1, Q, hP, hM1, hQ, hcv⟩
    have hM1' : M1 = [sm] := origEncode_singleton_inj (hsmv.symm.trans hM1)
    subst hM1'
    exact ⟨sm, hsmR, P, Q, hP, hQ, hcv⟩
  · rintro ⟨sm, hsmR, P, Q, hP, hQ, hcv⟩
    let y : HigherObj M.Carrier := baseObj M (M.natEmbed (origEncode [sm]))
    refine ⟨y, ?_⟩
    let env1 : Fin (d + 1) → HigherObj M.Carrier := choraPushEnv y env
    change ChoraEvalWith M trPred _ hb x env1 Fin.elim0
    rw [andF_eval_canon M trPred _ _ hb hstdW hr1 x env1 Fin.elim0]
    constructor
    · exact (stdNatF_eval M trPred (var 0) hstdW hvar0 x env1 Fin.elim0).2
        ⟨origEncode [sm], choraEvalTerm_var_zero M y x env hvar0⟩
    rw [andF_eval_canon M trPred _ _ hr1 hsymW hcatW x env1 Fin.elim0]
    constructor
    · exact (formCodeSymAt_eval rmid M trPred (var 0) hvar0 hsymW x env1 Fin.elim0
        (origEncode [sm]) (choraEvalTerm_var_zero M y x env hvar0)).2 ⟨sm, hsmR, rfl⟩
    · have hlpE : ChoraEvalTerm M (liftTerm 1 p) hl1p x env1 = baseObj M (M.natEmbed pv) := by
        dsimp only [env1]; rw [eval_lift1 M p hl1p y x env hp, hpe]
      have hlqE : ChoraEvalTerm M (liftTerm 1 q) hl1q x env1 = baseObj M (M.natEmbed qv) := by
        dsimp only [env1]; rw [eval_lift1 M q hl1q y x env hq, hqe]
      have hlcE : ChoraEvalTerm M (liftTerm 1 code) hl1c x env1 = baseObj M (M.natEmbed cv) := by
        dsimp only [env1]; rw [eval_lift1 M code hl1c y x env hcode, hce]
      exact (origSeqConcat3F_eval_nat M trPred (liftTerm 1 p) (var 0)
        (liftTerm 1 q) (liftTerm 1 code) hl1p hvar0 hl1q hl1c hcatW x env1 Fin.elim0
        pv (origEncode [sm]) qv cv hlpE (choraEvalTerm_var_zero M y x env hvar0) hlqE hlcE).2
        ⟨P, [sm], Q, hP, rfl, hQ, hcv⟩

theorem formSyntaxChildF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) (useTheta : Bool) (kc : ℕ)
    {d cd : ℕ} (c : ChoraTerm) (hc : WellScopedChoraTerm d c = true)
    (h : WellScopedChora d cd (origSyntaxChildF.{u} kc useTheta c) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) (cv : ℕ)
    (hce : ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed cv)) :
    ChoraEvalWith M trPred (origSyntaxChildF.{u} kc useTheta c) h x env cEnv ↔
      FormSyntaxChildCode useTheta kc cv := by
  have h0 := origSyntaxChildF_wellScoped (kc := kc) (useTheta := useTheta) hc
  rw [choraEvalWith_cd_drop M trPred _ h0 h x env cEnv]
  unfold origSyntaxChildF
  have hbody := wf_existsF_body h0
  have hbody2 := wf_existsF_body hbody
  have hkindW := wf_andF_left hbody2
  have hrest := wf_andF_right hbody2
  have harityW := wf_andF_left hrest
  have hgenW := wf_andF_right hrest
  have hvar1 : WellScopedChoraTerm (d + 2) (var 1) = true := wellScoped_var (d := d + 2) (k := 1) (by omega)
  have hvar0 : WellScopedChoraTerm (d + 2) (var 0) = true := wellScoped_var (d := d + 2) (by omega)
  have hlc : WellScopedChoraTerm (d + 2) (liftTerm 2 c) = true := wellScoped_liftTerm 2 hc
  rw [existsF_eval_canon M trPred _ h0 hbody x env Fin.elim0]
  constructor
  · rintro ⟨y1, hy1⟩
    rw [existsF_eval_canon M trPred _ hbody hbody2 x (choraPushEnv y1 env) Fin.elim0] at hy1
    rcases hy1 with ⟨y0, hy0⟩
    rw [andF_eval_canon M trPred _ _ hbody2 hkindW hrest x
      (choraPushEnv y0 (choraPushEnv y1 env)) Fin.elim0] at hy0
    rcases hy0 with ⟨hkE, hrestE⟩
    rw [andF_eval_canon M trPred _ _ hrest harityW hgenW x _ Fin.elim0] at hrestE
    rcases hrestE with ⟨haE, hgenE⟩
    have hk1 := (constNatF_eval M trPred kc (var 1) hkindW hvar1 x _ Fin.elim0).1 hkE
    have hk0 := (constNatF_eval M trPred 0 (var 0) harityW hvar0 x _ Fin.elim0).1 haE
    have h1e : ChoraEvalTerm M (var 1) hvar1 x
        (choraPushEnv y0 (choraPushEnv y1 env)) = y1 := by
      rw [choraEvalTerm_var_succ_auto M y0 x (choraPushEnv y1 env) hvar1]
      exact choraEvalTerm_var_zero M y1 x env _
    have h0e : ChoraEvalTerm M (var 0) hvar0 x
        (choraPushEnv y0 (choraPushEnv y1 env)) = y0 :=
      choraEvalTerm_var_zero M y0 x _ hvar0
    have hkev : ChoraEvalTerm M (var 1) hvar1 x
        (choraPushEnv y0 (choraPushEnv y1 env)) = baseObj M (M.natEmbed kc) :=
      h1e.trans hk1
    have h0ev : ChoraEvalTerm M (var 0) hvar0 x
        (choraPushEnv y0 (choraPushEnv y1 env)) = baseObj M (M.natEmbed 0) :=
      h0e.trans hk0
    have hcev : ChoraEvalTerm M (liftTerm 2 c) hlc x
        (choraPushEnv y0 (choraPushEnv y1 env)) = baseObj M (M.natEmbed cv) := by
      rw [eval_lift2 M c hlc y0 y1 x env hc, hce]
    have hgen := (origSyntaxGenF_eval_nat M trPred useTheta (var 1) (liftTerm 2 c) (var 0)
      hvar1 hlc hvar0 hgenW x _ Fin.elim0 kc cv 0 hkev hcev h0ev).1 hgenE
    rcases hgen with ⟨hk, _, t, ht, hcv⟩ | ⟨hk, ts, hts, hcv, hlen⟩ | ⟨hk, _, P, hP, hcv⟩
    · exact Or.inl ⟨hk, t, ht, hcv⟩
    · exact Or.inr (Or.inl ⟨hk, ts, hts, hcv, hlen⟩)
    · exact Or.inr (Or.inr ⟨hk, P, hP, hcv⟩)
  · intro hcode
    let y1 : HigherObj M.Carrier := baseObj M (M.natEmbed kc)
    let y0 : HigherObj M.Carrier := baseObj M (M.natEmbed 0)
    refine ⟨y1, ?_⟩
    rw [existsF_eval_canon M trPred _ hbody hbody2 x (choraPushEnv y1 env) Fin.elim0]
    refine ⟨y0, ?_⟩
    rw [andF_eval_canon M trPred _ _ hbody2 hkindW hrest x
      (choraPushEnv y0 (choraPushEnv y1 env)) Fin.elim0]
    constructor
    · exact (constNatF_eval M trPred kc (var 1) hkindW hvar1 x _ Fin.elim0).2 (by
        rw [choraEvalTerm_var_succ_auto M y0 x (choraPushEnv y1 env) hvar1]
        exact choraEvalTerm_var_zero M y1 x env _)
    rw [andF_eval_canon M trPred _ _ hrest harityW hgenW x _ Fin.elim0]
    constructor
    · exact (constNatF_eval M trPred 0 (var 0) harityW hvar0 x _ Fin.elim0).2
        (choraEvalTerm_var_zero M y0 x _ hvar0)
    · have h1e : ChoraEvalTerm M (var 1) hvar1 x
          (choraPushEnv y0 (choraPushEnv y1 env)) = baseObj M (M.natEmbed kc) := by
        rw [choraEvalTerm_var_succ_auto M y0 x (choraPushEnv y1 env) hvar1]
        exact choraEvalTerm_var_zero M y1 x env _
      have h0e : ChoraEvalTerm M (var 0) hvar0 x
          (choraPushEnv y0 (choraPushEnv y1 env)) = baseObj M (M.natEmbed 0) :=
        choraEvalTerm_var_zero M y0 x _ hvar0
      have hcev : ChoraEvalTerm M (liftTerm 2 c) hlc x
          (choraPushEnv y0 (choraPushEnv y1 env)) = baseObj M (M.natEmbed cv) := by
        rw [eval_lift2 M c hlc y0 y1 x env hc, hce]
      refine (origSyntaxGenF_eval_nat M trPred useTheta (var 1) (liftTerm 2 c) (var 0)
        hvar1 hlc hvar0 hgenW x _ Fin.elim0 kc cv 0 h1e hcev h0e).2 ?_
      rcases hcode with ⟨hk, t, ht, hcv⟩ | ⟨hk, ts, hts, hcv, hlen⟩ | ⟨hk, P, hP, hcv⟩
      · exact Or.inl ⟨hk, rfl, t, ht, hcv⟩
      · exact Or.inr (Or.inl ⟨hk, ts, hts, hcv, hlen⟩)
      · exact Or.inr (Or.inr ⟨hk, rfl, P, hP, hcv⟩)

theorem origSatFormMemExtraF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (useTheta : Bool) (A B C D E F : HigherObj M.Carrier) (dv ev fv : ℕ)
    (hD : D = baseObj M (M.natEmbed dv))
    (hE : E = baseObj M (M.natEmbed ev))
    (hF : F = baseObj M (M.natEmbed fv))
    (h : WellScopedChora 6 cd (origSatFormMemExtraF.{u} useTheta (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) = true)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origSatFormMemExtraF.{u} useTheta (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) h x
        (origRuleEnv A B C D E F Fin.elim0) cEnv ↔
      FormSyntaxChildCode useTheta 0 dv ∧ FormSyntaxChildCode useTheta 0 ev ∧
        FormInfixCode OrigSymMemPred dv ev fv := by
  have hvar2 : WellScopedChoraTerm 6 (var 2) = true := wellScoped_var (d := 6) (k := 2) (by omega)
  have hvar1 : WellScopedChoraTerm 6 (var 1) = true := wellScoped_var (d := 6) (k := 1) (by omega)
  have hvar0 : WellScopedChoraTerm 6 (var 0) = true := wellScoped_var (d := 6) (by omega)
  have hdv : ChoraEvalTerm M (var 2) hvar2 x (origRuleEnv A B C D E F Fin.elim0) =
      baseObj M (M.natEmbed dv) := by
    rw [formEval_var2_ruleEnv]; exact hD
  have hev : ChoraEvalTerm M (var 1) hvar1 x (origRuleEnv A B C D E F Fin.elim0) =
      baseObj M (M.natEmbed ev) := by
    rw [formEval_var1_ruleEnv]; exact hE
  have hfv : ChoraEvalTerm M (var 0) hvar0 x (origRuleEnv A B C D E F Fin.elim0) =
      baseObj M (M.natEmbed fv) := by
    rw [formEval_var0_ruleEnv]; exact hF
  unfold origSatFormMemExtraF at h ⊢
  have hleft := wf_andF_left h
  have hright := wf_andF_right h
  have hright1 := wf_andF_left hright
  have hright2 := wf_andF_right hright
  rw [andF_eval_canon M trPred _ _ h hleft hright x (origRuleEnv A B C D E F Fin.elim0) cEnv]
  constructor
  · rintro ⟨hch1, hrest⟩
    rw [andF_eval_canon M trPred _ _ hright hright1 hright2 x _ cEnv] at hrest
    rcases hrest with ⟨hch2, hbin⟩
    exact ⟨(formSyntaxChildF_eval M trPred useTheta 0 (var 2) hvar2 hleft x _ cEnv dv hdv).1 hch1,
      (formSyntaxChildF_eval M trPred useTheta 0 (var 1) hvar1 hright1 x _ cEnv ev hev).1 hch2,
      (formCodeInfixF_eval origSymMemR M trPred (var 2) (var 1) (var 0)
        hvar2 hvar1 hvar0 hright2 x _ cEnv dv ev fv hdv hev hfv).1 hbin⟩
  · rintro ⟨hch1, hch2, hbin⟩
    constructor
    · exact (formSyntaxChildF_eval M trPred useTheta 0 (var 2) hvar2 hleft x _ cEnv dv hdv).2 hch1
    rw [andF_eval_canon M trPred _ _ hright hright1 hright2 x _ cEnv]
    exact ⟨(formSyntaxChildF_eval M trPred useTheta 0 (var 1) hvar1 hright1 x _ cEnv ev hev).2 hch2,
      (formCodeInfixF_eval origSymMemR M trPred (var 2) (var 1) (var 0)
        hvar2 hvar1 hvar0 hright2 x _ cEnv dv ev fv hdv hev hfv).2 hbin⟩

theorem origSatFormImpExtraF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (useTheta : Bool) (A B C D E F : HigherObj M.Carrier) (dv ev fv : ℕ)
    (hD : D = baseObj M (M.natEmbed dv))
    (hE : E = baseObj M (M.natEmbed ev))
    (hF : F = baseObj M (M.natEmbed fv))
    (h : WellScopedChora 6 cd (origSatFormImpExtraF.{u} useTheta (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) = true)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origSatFormImpExtraF.{u} useTheta (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) h x
        (origRuleEnv A B C D E F Fin.elim0) cEnv ↔
      FormSyntaxChildCode useTheta 2 dv ∧ FormSyntaxChildCode useTheta 2 ev ∧
        FormBinCode OrigSymLpPred OrigSymImpPred OrigSymRpPred dv ev fv := by
  have hvar2 : WellScopedChoraTerm 6 (var 2) = true := wellScoped_var (d := 6) (k := 2) (by omega)
  have hvar1 : WellScopedChoraTerm 6 (var 1) = true := wellScoped_var (d := 6) (k := 1) (by omega)
  have hvar0 : WellScopedChoraTerm 6 (var 0) = true := wellScoped_var (d := 6) (by omega)
  have hdv : ChoraEvalTerm M (var 2) hvar2 x (origRuleEnv A B C D E F Fin.elim0) =
      baseObj M (M.natEmbed dv) := by
    rw [formEval_var2_ruleEnv]; exact hD
  have hev : ChoraEvalTerm M (var 1) hvar1 x (origRuleEnv A B C D E F Fin.elim0) =
      baseObj M (M.natEmbed ev) := by
    rw [formEval_var1_ruleEnv]; exact hE
  have hfv : ChoraEvalTerm M (var 0) hvar0 x (origRuleEnv A B C D E F Fin.elim0) =
      baseObj M (M.natEmbed fv) := by
    rw [formEval_var0_ruleEnv]; exact hF
  unfold origSatFormImpExtraF at h ⊢
  have hleft := wf_andF_left h
  have hright := wf_andF_right h
  have hright1 := wf_andF_left hright
  have hright2 := wf_andF_right hright
  rw [andF_eval_canon M trPred _ _ h hleft hright x (origRuleEnv A B C D E F Fin.elim0) cEnv]
  constructor
  · rintro ⟨hch1, hrest⟩
    rw [andF_eval_canon M trPred _ _ hright hright1 hright2 x _ cEnv] at hrest
    rcases hrest with ⟨hch2, hbin⟩
    exact ⟨(formSyntaxChildF_eval M trPred useTheta 2 (var 2) hvar2 hleft x _ cEnv dv hdv).1 hch1,
      (formSyntaxChildF_eval M trPred useTheta 2 (var 1) hvar1 hright1 x _ cEnv ev hev).1 hch2,
      (formCodeBinF_eval origSymLpR origSymImpR origSymRpR M trPred (var 2) (var 1) (var 0)
        hvar2 hvar1 hvar0 hright2 x _ cEnv dv ev fv hdv hev hfv).1 hbin⟩
  · rintro ⟨hch1, hch2, hbin⟩
    constructor
    · exact (formSyntaxChildF_eval M trPred useTheta 2 (var 2) hvar2 hleft x _ cEnv dv hdv).2 hch1
    rw [andF_eval_canon M trPred _ _ hright hright1 hright2 x _ cEnv]
    exact ⟨(formSyntaxChildF_eval M trPred useTheta 2 (var 1) hvar1 hright1 x _ cEnv ev hev).2 hch2,
      (formCodeBinF_eval origSymLpR origSymImpR origSymRpR M trPred (var 2) (var 1) (var 0)
        hvar2 hvar1 hvar0 hright2 x _ cEnv dv ev fv hdv hev hfv).2 hbin⟩

theorem formCodeWrapSymF_eval {R₁ R₂ R₃ : ℕ → Prop}
    (r₁ : ChoraRel1.{u} R₁) (r₂ : ChoraRel1.{u} R₂) (r₃ : ChoraRel1.{u} R₃)
    (M : UniverseModel.{u}) (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d cd : ℕ} (t code : ChoraTerm)
    (ht : WellScopedChoraTerm d t = true) (hcode : WellScopedChoraTerm d code = true)
    (h : WellScopedChora d cd (origCodeWrapSymF.{u} r₁ r₂ r₃ t code) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) (tv cv : ℕ)
    (hte : ChoraEvalTerm M t ht x env = baseObj M (M.natEmbed tv))
    (hce : ChoraEvalTerm M code hcode x env = baseObj M (M.natEmbed cv)) :
    ChoraEvalWith M trPred (origCodeWrapSymF.{u} r₁ r₂ r₃ t code) h x env cEnv ↔
      ∃ s₁ s₂ s₃ : ℕ, R₁ s₁ ∧ R₂ s₂ ∧ R₃ s₃ ∧ ∃ P : List ℕ, tv = origEncode P ∧
        cv = origEncode ([s₁] ++ [s₂] ++ P ++ [s₃]) := by
  have h0 := origCodeWrapSymF_wellScoped r₁ r₂ r₃ ht hcode
  rw [choraEvalWith_cd_drop M trPred _ h0 h x env cEnv]
  unfold origCodeWrapSymF origCodePre2F at h0 ⊢
  have hb := wf_existsF_body h0
  have hb2 := wf_existsF_body hb
  have hstd1W := wf_andF_left hb2
  have hr1 := wf_andF_right hb2
  have hstd0W := wf_andF_left hr1
  have hr2 := wf_andF_right hr1
  have hpreW := wf_andF_left hr2
  have hr3 := wf_andF_right hr2
  have hr3W := wf_andF_left hr3
  have hcat3W := wf_andF_right hr3
  have hvar1 : WellScopedChoraTerm (d + 2) (var 1) = true := wellScoped_var (d := d + 2) (k := 1) (by omega)
  have hvar0 : WellScopedChoraTerm (d + 2) (var 0) = true := wellScoped_var (d := d + 2) (by omega)
  have hl2t : WellScopedChoraTerm (d + 2) (liftTerm 2 t) = true := wellScoped_liftTerm 2 ht
  have hl2c : WellScopedChoraTerm (d + 2) (liftTerm 2 code) = true := wellScoped_liftTerm 2 hcode
  rw [existsF_eval_canon M trPred _ h0 hb x env Fin.elim0]
  constructor
  · rintro ⟨y1, hy1⟩
    rw [existsF_eval_canon M trPred _ hb hb2 x (choraPushEnv y1 env) Fin.elim0] at hy1
    rcases hy1 with ⟨y0, hy0⟩
    let env2 : Fin (d + 2) → HigherObj M.Carrier := choraPushEnv y0 (choraPushEnv y1 env)
    have henv2 : env2 = choraPushEnv y0 (choraPushEnv y1 env) := rfl
    rw [← henv2] at hy0
    rw [andF_eval_canon M trPred _ _ hb2 hstd1W hr1 x env2 Fin.elim0] at hy0
    rcases hy0 with ⟨hstd1E, hr1E⟩
    rw [andF_eval_canon M trPred _ _ hr1 hstd0W hr2 x env2 Fin.elim0] at hr1E
    rcases hr1E with ⟨hstd0E, hr2E⟩
    rw [andF_eval_canon M trPred _ _ hr2 hpreW hr3 x env2 Fin.elim0] at hr2E
    rcases hr2E with ⟨hpreE, hr3E⟩
    rw [andF_eval_canon M trPred _ _ hr3 hr3W hcat3W x env2 Fin.elim0] at hr3E
    rcases hr3E with ⟨hr3E, hcat3E⟩
    have hvar1e2 : ChoraEvalTerm M (var 1) hvar1 x env2 = y1 := by
      dsimp only [env2]
      rw [choraEvalTerm_var_succ_auto M y0 x (choraPushEnv y1 env) hvar1]
      exact choraEvalTerm_var_zero M y1 x env _
    have hvar0e2 : ChoraEvalTerm M (var 0) hvar0 x env2 = y0 :=
      choraEvalTerm_var_zero M y0 x _ hvar0
    rcases (stdNatF_eval M trPred (var 1) hstd1W hvar1 x env2 Fin.elim0).1 hstd1E with
      ⟨n1, hn1⟩
    have hy1n : y1 = baseObj M (M.natEmbed n1) := by rw [← hvar1e2]; exact hn1
    rcases (stdNatF_eval M trPred (var 0) hstd0W hvar0 x env2 Fin.elim0).1 hstd0E with
      ⟨n0, hn0⟩
    have hy0n : y0 = baseObj M (M.natEmbed n0) := by rw [← hvar0e2]; exact hn0
    have hpb := wf_existsF_body hpreW
    have hpb2 := wf_existsF_body hpb
    have hzstd1W := wf_andF_left hpb2
    have hzr1 := wf_andF_right hpb2
    have hzstd0W := wf_andF_left hzr1
    have hzr2 := wf_andF_right hzr1
    have hzsym1W := wf_andF_left hzr2
    have hzr3 := wf_andF_right hzr2
    have hzsym2W := wf_andF_left hzr3
    have hzcatW := wf_andF_right hzr3
    rw [existsF_eval_canon M trPred _ hpreW hpb x env2 Fin.elim0] at hpreE
    rcases hpreE with ⟨z1, hz1⟩
    rw [existsF_eval_canon M trPred _ hpb hpb2 x (choraPushEnv z1 env2) Fin.elim0] at hz1
    rcases hz1 with ⟨z0, hz0⟩
    let env4 : Fin (d + 4) → HigherObj M.Carrier := choraPushEnv z0 (choraPushEnv z1 env2)
    have henv4 : env4 = choraPushEnv z0 (choraPushEnv z1 env2) := rfl
    rw [← henv4] at hz0
    rw [andF_eval_canon M trPred _ _ hpb2 hzstd1W hzr1 x env4 Fin.elim0] at hz0
    rcases hz0 with ⟨hzstd1E, hzr1E⟩
    rw [andF_eval_canon M trPred _ _ hzr1 hzstd0W hzr2 x env4 Fin.elim0] at hzr1E
    rcases hzr1E with ⟨hzstd0E, hzr2E⟩
    rw [andF_eval_canon M trPred _ _ hzr2 hzsym1W hzr3 x env4 Fin.elim0] at hzr2E
    rcases hzr2E with ⟨hzsym1E, hzr3E⟩
    rw [andF_eval_canon M trPred _ _ hzr3 hzsym2W hzcatW x env4 Fin.elim0] at hzr3E
    rcases hzr3E with ⟨hzsym2E, hzcatE⟩
    have hvar1_4 : WellScopedChoraTerm (d + 4) (var 1) = true := wellScoped_var (d := d + 4) (k := 1) (by omega)
    have hvar0_4 : WellScopedChoraTerm (d + 4) (var 0) = true := wellScoped_var (d := d + 4) (by omega)
    have hvar1e4 : ChoraEvalTerm M (var 1) hvar1_4 x env4 = z1 := by
      dsimp only [env4]
      rw [choraEvalTerm_var_succ_auto M z0 x (choraPushEnv z1 env2) hvar1_4]
      exact choraEvalTerm_var_zero M z1 x env2 _
    have hvar0e4 : ChoraEvalTerm M (var 0) hvar0_4 x env4 = z0 :=
      choraEvalTerm_var_zero M z0 x _ hvar0_4
    rcases (stdNatF_eval M trPred (var 1) hzstd1W hvar1_4 x env4 Fin.elim0).1 hzstd1E with
      ⟨nz1, hnz1⟩
    have hz1n : z1 = baseObj M (M.natEmbed nz1) := by rw [← hvar1e4]; exact hnz1
    rcases (stdNatF_eval M trPred (var 0) hzstd0W hvar0_4 x env4 Fin.elim0).1 hzstd0E with
      ⟨nz0, hnz0⟩
    have hz0n : z0 = baseObj M (M.natEmbed nz0) := by rw [← hvar0e4]; exact hnz0
    have hs1 := (formCodeSymAt_eval r₁ M trPred (var 1) hvar1_4 hzsym1W x env4 Fin.elim0
      nz1 (by rw [hvar1e4]; exact hz1n)).1 hzsym1E
    rcases hs1 with ⟨s1, hs1R, hs1v⟩
    have hs2 := (formCodeSymAt_eval r₂ M trPred (var 0) hvar0_4 hzsym2W x env4 Fin.elim0
      nz0 (by rw [hvar0e4]; exact hz0n)).1 hzsym2E
    rcases hs2 with ⟨s2, hs2R, hs2v⟩
    have hl2v : WellScopedChoraTerm (d + 4) (liftTerm 2 (var 1)) = true := wellScoped_liftTerm 2 hvar1
    have hl2vE : ChoraEvalTerm M (liftTerm 2 (var 1)) hl2v x env4 = baseObj M (M.natEmbed n1) := by
      rw [eval_lift2 M (var 1) hl2v z0 z1 x env2 hvar1]
      rw [hvar1e2]; exact hy1n
    have hcatR := (origSeqConcatF_eval_nat M trPred (var 1) (var 0) (liftTerm 2 (var 1))
      hvar1_4 hvar0_4 hl2v hzcatW x env4 Fin.elim0 nz1 nz0 n1
      (by rw [hvar1e4]; exact hz1n) (by rw [hvar0e4]; exact hz0n) hl2vE).1 hzcatE
    rcases hcatR with ⟨A, B, hA, hB, hAB⟩
    have hA' : A = [s1] := origEncode_singleton_inj (hs1v.symm.trans hA)
    have hB' : B = [s2] := origEncode_singleton_inj (hs2v.symm.trans hB)
    rw [hA', hB'] at hAB
    have hn1eq : n1 = origEncode ([s1] ++ [s2]) := hAB
    have hs3 := (formCodeSymAt_eval r₃ M trPred (var 0) hvar0 hr3W x env2 Fin.elim0 n0
      (by rw [hvar0e2]; exact hy0n)).1 hr3E
    rcases hs3 with ⟨s3, hs3R, hs3v⟩
    have hlt2E : ChoraEvalTerm M (liftTerm 2 t) hl2t x env2 = baseObj M (M.natEmbed tv) := by
      rw [eval_lift2 M t hl2t y0 y1 x env ht, hte]
    have hl2cE : ChoraEvalTerm M (liftTerm 2 code) hl2c x env2 = baseObj M (M.natEmbed cv) := by
      rw [eval_lift2 M code hl2c y0 y1 x env hcode, hce]
    have hcat3R := (origSeqConcat3F_eval_nat M trPred (var 1) (liftTerm 2 t) (var 0)
      (liftTerm 2 code) hvar1 hl2t hvar0 hl2c hcat3W x env2 Fin.elim0 n1 tv n0 cv
      (by rw [hvar1e2]; exact hy1n) hlt2E (by rw [hvar0e2]; exact hy0n) hl2cE).1 hcat3E
    rcases hcat3R with ⟨A2, B2, C2, hA2, hB2, hC2, hcv⟩
    have hA2' : A2 = [s1] ++ [s2] := (origEncode_injective (hn1eq.symm.trans hA2)).symm
    have hC2' : C2 = [s3] := origEncode_singleton_inj (hs3v.symm.trans hC2)
    subst hA2'; subst hC2'
    exact ⟨s1, s2, s3, hs1R, hs2R, hs3R, B2, hB2, hcv⟩
  · rintro ⟨s1, s2, s3, hs1R, hs2R, hs3R, P, htv, hcv⟩
    let y1 : HigherObj M.Carrier := baseObj M (M.natEmbed (origEncode ([s1] ++ [s2])))
    let y0 : HigherObj M.Carrier := baseObj M (M.natEmbed (origEncode [s3]))
    refine ⟨y1, ?_⟩
    rw [existsF_eval_canon M trPred _ hb hb2 x (choraPushEnv y1 env) Fin.elim0]
    refine ⟨y0, ?_⟩
    let env2 : Fin (d + 2) → HigherObj M.Carrier := choraPushEnv y0 (choraPushEnv y1 env)
    have henv2 : env2 = choraPushEnv y0 (choraPushEnv y1 env) := rfl
    have hvar1e2 : ChoraEvalTerm M (var 1) hvar1 x env2 = y1 := by
      dsimp only [env2]
      rw [choraEvalTerm_var_succ_auto M y0 x (choraPushEnv y1 env) hvar1]
      exact choraEvalTerm_var_zero M y1 x env _
    have hvar0e2 : ChoraEvalTerm M (var 0) hvar0 x env2 = y0 :=
      choraEvalTerm_var_zero M y0 x _ hvar0
    change ChoraEvalWith M trPred _ hb2 x env2 Fin.elim0
    rw [andF_eval_canon M trPred _ _ hb2 hstd1W hr1 x env2 Fin.elim0]
    constructor
    · exact (stdNatF_eval M trPred (var 1) hstd1W hvar1 x env2 Fin.elim0).2
        ⟨origEncode ([s1] ++ [s2]), by
          dsimp only [env2, y1]
          rw [choraEvalTerm_var_succ_auto M y0 x (choraPushEnv y1 env) hvar1]
          exact choraEvalTerm_var_zero M y1 x env _⟩
    rw [andF_eval_canon M trPred _ _ hr1 hstd0W hr2 x env2 Fin.elim0]
    constructor
    · exact (stdNatF_eval M trPred (var 0) hstd0W hvar0 x env2 Fin.elim0).2
        ⟨origEncode [s3], choraEvalTerm_var_zero M y0 x _ hvar0⟩
    rw [andF_eval_canon M trPred _ _ hr2 hpreW hr3 x env2 Fin.elim0]
    constructor
    · have hpb := wf_existsF_body hpreW
      have hpb2 := wf_existsF_body hpb
      have hzstd1W := wf_andF_left hpb2
      have hzr1 := wf_andF_right hpb2
      have hzstd0W := wf_andF_left hzr1
      have hzr2 := wf_andF_right hzr1
      have hzsym1W := wf_andF_left hzr2
      have hzr3 := wf_andF_right hzr2
      have hzsym2W := wf_andF_left hzr3
      have hzcatW := wf_andF_right hzr3
      let z1 : HigherObj M.Carrier := baseObj M (M.natEmbed (origEncode [s1]))
      let z0 : HigherObj M.Carrier := baseObj M (M.natEmbed (origEncode [s2]))
      rw [existsF_eval_canon M trPred _ hpreW hpb x env2 Fin.elim0]
      refine ⟨z1, ?_⟩
      rw [existsF_eval_canon M trPred _ hpb hpb2 x (choraPushEnv z1 env2) Fin.elim0]
      refine ⟨z0, ?_⟩
      let env4 : Fin (d + 4) → HigherObj M.Carrier := choraPushEnv z0 (choraPushEnv z1 env2)
      have henv4 : env4 = choraPushEnv z0 (choraPushEnv z1 env2) := rfl
      change ChoraEvalWith M trPred _ hpb2 x env4 Fin.elim0
      have hvar1_4 : WellScopedChoraTerm (d + 4) (var 1) = true := wellScoped_var (d := d + 4) (k := 1) (by omega)
      have hvar0_4 : WellScopedChoraTerm (d + 4) (var 0) = true := wellScoped_var (d := d + 4) (by omega)
      have hz1e : ChoraEvalTerm M (var 1) hvar1_4 x env4 = z1 := by
        dsimp only [env4]
        rw [choraEvalTerm_var_succ_auto M z0 x (choraPushEnv z1 env2) hvar1_4]
        exact choraEvalTerm_var_zero M z1 x env2 _
      have hz0e : ChoraEvalTerm M (var 0) hvar0_4 x env4 = z0 :=
        choraEvalTerm_var_zero M z0 x _ hvar0_4
      rw [andF_eval_canon M trPred _ _ hpb2 hzstd1W hzr1 x env4 Fin.elim0]
      constructor
      · exact (stdNatF_eval M trPred (var 1) hzstd1W hvar1_4 x env4 Fin.elim0).2
          ⟨origEncode [s1], by rw [hz1e]⟩
      rw [andF_eval_canon M trPred _ _ hzr1 hzstd0W hzr2 x env4 Fin.elim0]
      constructor
      · exact (stdNatF_eval M trPred (var 0) hzstd0W hvar0_4 x env4 Fin.elim0).2
          ⟨origEncode [s2], by rw [hz0e]⟩
      rw [andF_eval_canon M trPred _ _ hzr2 hzsym1W hzr3 x env4 Fin.elim0]
      constructor
      · exact (formCodeSymAt_eval r₁ M trPred (var 1) hvar1_4 hzsym1W x env4 Fin.elim0
          (origEncode [s1]) (by rw [hz1e])).2 ⟨s1, hs1R, rfl⟩
      rw [andF_eval_canon M trPred _ _ hzr3 hzsym2W hzcatW x env4 Fin.elim0]
      constructor
      · exact (formCodeSymAt_eval r₂ M trPred (var 0) hvar0_4 hzsym2W x env4 Fin.elim0
          (origEncode [s2]) (by rw [hz0e])).2 ⟨s2, hs2R, rfl⟩
      · have hvar1e2 : ChoraEvalTerm M (var 1) hvar1 x env2 = y1 := by
          dsimp only [env2]
          rw [choraEvalTerm_var_succ_auto M y0 x (choraPushEnv y1 env) hvar1]
          exact choraEvalTerm_var_zero M y1 x env _
        have hvar0e2 : ChoraEvalTerm M (var 0) hvar0 x env2 = y0 :=
          choraEvalTerm_var_zero M y0 x _ hvar0
        have hl2v : WellScopedChoraTerm (d + 4) (liftTerm 2 (var 1)) = true := wellScoped_liftTerm 2 hvar1
        have hl2vE : ChoraEvalTerm M (liftTerm 2 (var 1)) hl2v x env4 =
            baseObj M (M.natEmbed (origEncode ([s1] ++ [s2]))) := by
          rw [eval_lift2 M (var 1) hl2v z0 z1 x env2 hvar1]
          rw [hvar1e2]
        exact (origSeqConcatF_eval_nat M trPred (var 1) (var 0) (liftTerm 2 (var 1))
          hvar1_4 hvar0_4 hl2v hzcatW x env4 Fin.elim0 (origEncode [s1])
          (origEncode [s2]) (origEncode ([s1] ++ [s2]))
          (by rw [hz1e])
          (by rw [hz0e]) hl2vE).2 ⟨[s1], [s2], rfl, rfl, rfl⟩
    rw [andF_eval_canon M trPred _ _ hr3 hr3W hcat3W x env2 Fin.elim0]
    constructor
    · exact (formCodeSymAt_eval r₃ M trPred (var 0) hvar0 hr3W x env2 Fin.elim0
        (origEncode [s3]) (by rw [hvar0e2])).2 ⟨s3, hs3R, rfl⟩
    · have hvar1e2 : ChoraEvalTerm M (var 1) hvar1 x env2 = y1 := by
        dsimp only [env2]
        rw [choraEvalTerm_var_succ_auto M y0 x (choraPushEnv y1 env) hvar1]
        exact choraEvalTerm_var_zero M y1 x env _
      have hvar0e2 : ChoraEvalTerm M (var 0) hvar0 x env2 = y0 :=
        choraEvalTerm_var_zero M y0 x _ hvar0
      have hlt2E : ChoraEvalTerm M (liftTerm 2 t) hl2t x env2 = baseObj M (M.natEmbed tv) := by
        rw [eval_lift2 M t hl2t y0 y1 x env ht, hte]
      have hl2cE : ChoraEvalTerm M (liftTerm 2 code) hl2c x env2 = baseObj M (M.natEmbed cv) := by
        rw [eval_lift2 M code hl2c y0 y1 x env hcode, hce]
      exact (origSeqConcat3F_eval_nat M trPred (var 1) (liftTerm 2 t) (var 0)
        (liftTerm 2 code) hvar1 hl2t hvar0 hl2c hcat3W x env2 Fin.elim0
        (origEncode ([s1] ++ [s2])) tv (origEncode [s3]) cv
        (by rw [hvar1e2]) hlt2E
        (by rw [hvar0e2]) hl2cE).2
        ⟨[s1] ++ [s2], P, [s3], rfl, htv, rfl, hcv⟩
