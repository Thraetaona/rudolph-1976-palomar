module

public import Frontier.RudolphSeamLines.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphSeamLines
open Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots
  Frontier.RudolphXPage Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphLagFinish Frontier.RudolphPageH1 Frontier.RudolphSingular
open scoped Classical
noncomputable section

open Frontier.RudolphSeamExact Frontier.RudolphWeights Frontier.RudolphYLine
  Frontier.RudolphGeometry Frontier.RudolphOriented Frontier.RudolphCircle
  Frontier.RudolphFlight Frontier.RudolphPageDual Frontier.RudolphMeasured Frontier.RudolphMonodromy
variable {N p : ℕ} [Fact p.Prime] {D : Forest N}
  {k V C : Type} [Field k] [Algebra (ZMod p) k] [AddCommGroup V] [Module k V]
    [AddCommGroup C] [Module (ZMod p) C] {f : (Fin N → k) →ₗ[k] V} {z : Fin N → C}


theorem twoTerms (h : Relations (p := p) D f z) (i j : Fin N) (c : ZMod p) :
    D.copies j • z j = c • (D.copies i • z i) ↔
    RudolphWeights.label D f j = algebraMap (ZMod p) k c • RudolphWeights.label D f i := by
  have H := h (Pi.single j 1 - Pi.single i c)
  simpa only [Pi.sub_apply, sub_smul, map_sub, Finset.sum_sub_distrib,
    Pi.single_apply,ite_smul,one_smul,zero_smul,apply_ite (algebraMap (ZMod p) k),map_one,map_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,sub_eq_zero,smul_neg,neg_inj,Finset.sum_neg_distrib,neg_eq_zero] using H

private theorem scaled {a b : C} {n m : ℕ} (hn : (n:ZMod p) ≠ 0) (hm : (m:ZMod p) ≠ 0) :
    (∃ t : ZMod p, t ≠ 0 ∧ m • b = t • (n • a)) ↔ ∃ c : ZMod p, c ≠ 0 ∧ b = c • a := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod p) m,← Nat.cast_smul_eq_nsmul (ZMod p) n]
  constructor
  · rintro ⟨t,nt,e⟩
    refine ⟨(m:ZMod p)⁻¹ * (t * n),mul_ne_zero (inv_ne_zero hm) (mul_ne_zero nt hn),?_⟩
    rw [mul_smul,mul_smul,← e,inv_smul_smul₀ hm]
  · rintro ⟨c,nc,e⟩
    refine ⟨(m:ZMod p) * (c * (n:ZMod p)⁻¹),mul_ne_zero hm (mul_ne_zero nc (inv_ne_zero hn)),?_⟩
    rw [mul_smul,mul_smul,inv_smul_smul₀ hn,e]

private theorem separates (reg : D.Regular) (par : D.Parity) (i : Fin N) :
    ∃ j, (i,j) ∈ D.cut i := by
  obtain ⟨a,ha,alone⟩ := reg.exclusive i
  by_contra bad
  have only : D.fiber i a = {i} := by
    ext j
    simp only [Forest.fiber,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    constructor
    · rintro ⟨block,inJ⟩
      by_contra neq
      exact bad ⟨j,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,block.symm,⟨rfl,le_rfl⟩,fun e => neq (alone j e inJ)⟩⟩
    · rintro rfl
      exact ⟨rfl,ha⟩
  have no := par i a ha
  rw [only,Finset.card_singleton] at no
  contradiction

theorem classify : Classify_Stmt := by
  intro N p _ D k V C _ _ _ _ _ _ f z rel unit odd reg par mult
  have reaches (i j : Fin N) (e : D.cut i = D.cut j) : D.Below j i := by
    obtain ⟨b,hb⟩ := separates reg par i
    rw [e] at hb
    exact (Finset.mem_filter.mp hb).2.2.1
  have L := RudolphWeights.lines D f odd mult
  have nz (i) : RudolphWeights.label D f i ≠ 0 := by
    obtain ⟨j,hj⟩ := separates reg par i
    exact (L i).1.mpr ⟨(i,j),hj⟩
  have inj : Function.Injective (RudolphWeights.label D f) := by
    intro i j h
    have e := ((L j).2.1 i).1.mp h
    exact reg.unique i j (reaches i j e).1
      (le_antisymm (reaches j i e.symm).2 (reaches i j e).2)
  have minus (i j : Fin N) (on : onLine D f i j) (ne : j ≠ i) :
      D.copies j • z j = -(D.copies i • z i) := by
    obtain ⟨c,hc,e⟩ := on
    rcases (L i).2.2 j c (nz i) hc e with rfl|rfl
    · rw [one_smul] at e
      exact (ne (inj e)).elim
    have ans := (twoTerms rel i j (-1)).mpr (by simpa using e)
    simpa using ans
  refine ⟨fun i h => nz i ((single rel i).mp (by rw [h,smul_zero])),?_,?_,minus,?_⟩
  · intro i j
    rw [← scaled (unit i) (unit j)]
    constructor
    · intro on
      by_cases same : j = i
      · exact ⟨1,one_ne_zero,by rw [same,one_smul]⟩
      exact ⟨-1,neg_ne_zero.mpr one_ne_zero,by rw [minus i j on same,neg_smul,one_smul]⟩
    · rintro ⟨c,hc,e⟩
      exact ⟨_,(map_ne_zero _).mpr hc,(twoTerms rel i j c).mp e⟩
  · intro i j
    simpa only [one_smul,map_one,inj.eq_iff] using (twoTerms rel i j 1)
  · intro i low j mem
    obtain ⟨on,dvd⟩ := (Finset.mem_filter.mp mem).2
    have cnt := le_antisymm (Nat.le_of_dvd (reg.level_pos i) dvd) (low.2 j on)
    refine ⟨cnt,?_,inj.eq_iff⟩
    split
    · next same => rw [same]
    · next ne =>
      have ans := minus i j on ne
      rw [cnt,← Nat.cast_smul_eq_nsmul (ZMod p),← Nat.cast_smul_eq_nsmul (ZMod p),
        ← smul_neg] at ans
      exact (smul_right_inj (unit i)).mp ans

set_option maxHeartbeats 900000 in
theorem actual : Actual_Stmt := by
  intro n m p _ kn idx pos G v ζ rev sel X _ K A F Z h x le R k tot c hold V q ω read conj diag
    r f b D nd spl lag C _ _ z rel
  obtain ⟨_,mod,two,nz,ord,_,faith,ins,recip,frob,_⟩ := sel
  obtain ⟨T,act,isom⟩ := symplectic k _ _ c hold ω read
  have turn (u : V) : time G.D (fun j => ζ ^ j) (q u) = q (T u) := by
    rw [← diag]
    exact congrArg q (LinearMap.congr_fun act.symm u)
  have num : Numeric D G.S := G.label.numeric
    (Classical.choose (RudolphSmoothForest.blocks G.D (LinearMap.range f)))
  have cab := (roots D G.S G.nz num p mod ζ ord).1
  have page : Page D b f (fun j => ζ ^ j) rev (frobeniusEquiv k p) := by
    refine ⟨LinearMap.BilinForm.Nondegenerate.congr q nd,faith,ins,recip,frob,?_,?_,?_,spl,
      Classical.choose_spec (RudolphSmoothForest.blocks G.D (LinearMap.range f))⟩
    · intro w
      obtain ⟨u,rfl⟩ := q.surjective w
      obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective _ u
      change rev.arrowCongr (frobeniusEquiv (GaloisField p 2) p).toEquiv (q (Submodule.Quotient.mk y)) ∈ f.range ↔ q (Submodule.Quotient.mk y) ∈ f.range
      rw [← conj y,through,through]
      obtain ⟨σ,onZ,_,_,nat⟩ := RudolphScalars.frobenius_action p
      let j := (sub Z.proj le).comp (slice R.lines 0)
      have e := (nat j).2 ((RudolphCocycles.coboundary k (Slice Z A h)).mkQ y)
      exact Iff.trans (iff_of_eq (congrArg (fun w => w ∈ LinearMap.range r)
        (onZ (Slice Z A h) y).symm)) e
    · rintro _ ⟨u,rfl⟩
      change time G.D _ (q (r u)) ∈ _
      rw [turn]
      exact (through q r _).mpr (by
        rw [show T (r u) = action k R 1 (r u) from LinearMap.congr_fun act _]
        exact tot.2.1 1 _ ⟨u,rfl⟩)
    · intro a d
      obtain ⟨u,rfl⟩ := q.surjective a
      obtain ⟨w,rfl⟩ := q.surjective d
      change b (time G.D _ (q u)) (time G.D _ (q w)) = b (q u) (q w)
      rw [turn,turn]
      simpa [b] using isom u w
  have geo := RudolphXPage.geometry D b f _ _ _ rev _ (seqOfLag b f (transport q r ω lag)) page
  have odd : (1 : k) ≠ -1 := by
    intro eq
    have bad : (2 : k) = 0 := by
      rw [show (2:k) = 1 + 1 by norm_num]
      exact eq_neg_iff_add_eq_zero.mp eq
    exact two ((algebraMap (ZMod p) k).injective (by rw [map_ofNat,map_zero]; exact bad))
  exact classify rel (fun i => (units num nz i).1) odd (RudolphWinding.regular D _ cab)
    geo.2.2 geo.1

end
end Frontier.RudolphSeamLines
