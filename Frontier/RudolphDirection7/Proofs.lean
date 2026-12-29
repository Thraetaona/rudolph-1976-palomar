module

public import Frontier.RudolphDirection7.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphDirection7
open Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots
  Frontier.RudolphXPage Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphLagFinish Frontier.RudolphPageH1 Frontier.RudolphSingular
open scoped Classical
noncomputable section

open Frontier.RudolphSeamExact Frontier.RudolphWeights Frontier.RudolphYLine
  Frontier.RudolphGeometry Frontier.RudolphOriented Frontier.RudolphCircle
  Frontier.RudolphFlight Frontier.RudolphPageDual Frontier.RudolphMeasured Frontier.RudolphMonodromy
open Frontier.RudolphSpace Frontier.RudolphZSurface
  Frontier.RudolphCaps Frontier.RudolphTrace Frontier.RudolphXTurn
set_option maxHeartbeats 2200000

-- The cut argument is from the private uniform-sign lemmas in RudolphYLine.
variable {n : ℕ} {D : Forest n} {ord : ℕ → ℕ} {k V : Type} [Field k] [AddCommGroup V]
  [Module k V] {F : (Fin n → k) →ₗ[k] V}

private lemma other (p : D.Parity) (i : Fin n) (a : ℕ) (ha : a ∈ D.atoms i) :
    ∃ j, j ≠ i ∧ D.block j = D.block i ∧ a ∈ D.atoms j := by
  by_contra bad
  have e : D.fiber i a = {i} := by
    ext j
    simp only [Forest.fiber,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    constructor
    · intro h
      by_contra ne
      exact bad ⟨j,ne,h⟩
    · rintro rfl
      exact ⟨rfl,ha⟩
  have impossible := p i a ha
  rw [e,Finset.card_singleton] at impossible
  contradiction

private lemma witness (g : D.Regular) (p : D.Parity) (i : Fin n) :
    ∃ j, (i,j) ∈ D.cut i := by
  obtain ⟨a,ha,alone⟩ := g.exclusive i
  obtain ⟨j,ne,hb,hj⟩ := other p i a ha
  exact ⟨j,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,hb.symm,⟨rfl,le_rfl⟩,fun e => ne (alone j e hj)⟩⟩

private lemma cuts (g : D.Regular) (p : D.Parity) : Function.Injective D.cut := by
  have one (i j : Fin n) (e : D.cut i = D.cut j) : D.Below j i := by
    obtain ⟨b,hb⟩ := witness g p i
    rw [e] at hb
    exact (Finset.mem_filter.mp hb).2.2.1
  intro i j eq
  exact g.unique i j (one i j eq).1 (le_antisymm (one j i eq.symm).2 (one i j eq).2)

private lemma uniform (c : Cable D ord) (hk : (1:k) ≠ -1)
    (m : Multipliers D F) (p : D.Parity) (bad : ¬ D.Paired) :
    ∃ i, least D F i ∧ ∀ j ∈ returning D F i,
      D.positive (D.root j) = D.positive (D.root i) := by
  have g := regular D ord c
  have L := lines D F hk m
  have nz (i : Fin n) : label D F i ≠ 0 := by
    obtain ⟨b,hb⟩ := witness g p i
    exact (L i).1.mpr ⟨_,hb⟩
  have inj : Function.Injective (label D F) := by
    intro a b h
    exact cuts g p (((L b).2.1 a).1.mp h)
  have neg (i j : Fin n) (on : onLine D F i j) (ne : j ≠ i) :
      label D F j = -label D F i := by
    obtain ⟨x,hx,e⟩ := on
    rcases (L i).2.2 j x (nz i) hx e with rfl|rfl
    · rw [one_smul] at e
      exact (ne (inj e)).elim
    simpa using e
  let ok := fun i => ∃ j, D.rev j = D.cut i ∧ D.copies j = D.copies i ∧
      D.positive (D.root j) ≠ D.positive (D.root i)
  have ex : (Finset.univ.filter fun i => ¬ok i).Nonempty := by
    by_contra h
    apply bad (pair D ord c p ?_)
    intro i
    by_contra e
    exact h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩⟩
  obtain ⟨i,hi,small⟩ := Finset.exists_min_image _ D.copies ex
  have low (j : Fin n) (on : onLine D F i j) : D.copies i ≤ D.copies j := by
    by_contra h
    have rev := neg i j on (fun e => h (le_of_eq (congrArg D.copies e.symm)))
    have none : ¬ok j := by
      rintro ⟨a,ha,hc,_⟩
      have e := ((L j).2.1 a).2.mpr ha
      rw [rev,neg_neg] at e
      exact h (le_of_eq ((congrArg D.copies (inj e)).symm.trans hc))
    exact h (small j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,none⟩))
  refine ⟨i,⟨nz i,low⟩,?_⟩
  intro j hj
  obtain ⟨on,dvd⟩ := (Finset.mem_filter.mp hj).2
  by_contra different
  have rev := neg i j on (fun e => different (congrArg (fun x => D.positive (D.root x)) e))
  exact (Finset.mem_filter.mp hi).2
    ⟨j,((L i).2.1 j).2.mp rev,le_antisymm (Nat.le_of_dvd (g.level_pos i) dvd) (low j on),different⟩

-- Reconstruct the action on actual restrictions, as in SeamLines.actual.
theorem select : Select_Stmt := by
  intro n m p _ kn idx pos G v ζ rev sel X _ K A F Z h x le R k di ct deg reg c hold V q ω read conj diag
    r f b D nd spl lag surv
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
        let d : C(↥(Z.proj ⁻¹' K),↥(Z.proj ⁻¹' K)) :=
          ⟨fun y => ⟨deck Z 1 y.val,y.property⟩,((reg.acts 1).comp continuous_subtype_val).subtype_mk _⟩
        exact (RudolphPageH1.image k R.lines (sub Z.proj le) d
          ⟨R.act 1,(R.act 1).continuous⟩ ((1:ℤ) : ℝ) (fun y t => Subtype.ext (R.split 1 y t)) 0).2 _ ⟨u,rfl⟩)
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
  apply uniform cab odd geo.1 geo.2.2
  intro good
  obtain ⟨j,hj⟩ := surv
  let nm : RudolphFinish.Names D kn idx pos := ⟨G.names.root,G.names.sign,G.names.build,G.names.knot⟩
  exact hj ((ct j).symm.trans (RudolphFinish.byType D kn idx pos di nm good j))

theorem sign : Sign_Stmt := by
  intro n ℓ S D K V _ _ _ F i ord num c same hℓ mod R A W _ _ _ _ _ _ _ s r T div cop hs P
  rw [sum_angles num mod div cop P]
  let O := P.actions
  let m : ℝ := (Nat.card (Fixed T) : ℝ) * Nat.card W
  have pos : 0 < m := by
    let _ : Nonempty (Fixed T) := ⟨⟨0,map_zero T⟩⟩
    exact mul_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos)
  have count (j : Fin n) (u : Fin (D.copies j)) (b : Bool) : number (O j u b) = m := by
    let a := O j u b
    have eq := (fixed_centers T a.a a.f s hs a.period).2.2
    change (Nat.card (Fixed (centers T a.a a.f)) : ℝ) = _
    rw [eq,Nat.cast_mul]
  have self : i ∈ returning D F i := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,⟨1,one_ne_zero,(one_smul _ _).symm⟩,dvd_refl _⟩
  have signs (j : Fin n) (h : j ∈ returning D F i) :
      if D.positive (D.root i) then 0 < localValue D j (displacement D F i j ℓ)
      else localValue D j (displacement D F i j ℓ) < 0 := by
    rw [← same j h]
    apply (local_sign D ord c j ℓ hℓ _ ?_).2
    unfold displacement
    split <;> simp
  change directed (D.positive (D.root i)) 0 (contributions D F i ℓ O)
  unfold directed contributions
  simp only [count,← mul_sub]
  by_cases hi : D.positive (D.root i) = true
  · rw [ite_eq_left hi]
    apply Finset.sum_pos _ ⟨i,self⟩
    intro j h
    have a := signs j h
    rw [ite_eq_left hi] at a
    apply Finset.sum_pos _ ⟨⟨0,c.level j⟩,Finset.mem_univ _⟩
    exact fun _ _ => mul_pos pos a
  · rw [ite_eq_right hi]
    apply Finset.sum_neg _ ⟨i,self⟩
    intro j h
    have a := signs j h
    rw [ite_eq_right hi] at a
    apply Finset.sum_neg _ ⟨⟨0,c.level j⟩,Finset.mem_univ _⟩
    exact fun _ _ => mul_neg_of_pos_of_neg pos a

end
end Frontier.RudolphDirection7
