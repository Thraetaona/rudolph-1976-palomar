module

public import Frontier.Portfolio08Extension.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000

noncomputable section
namespace Frontier.Portfolio08Extension
open Canon Finsupp Frontier.Review07LensCobordism Frontier.Portfolio07Link
open Frontier.Portfolio02Characters Frontier.Portfolio08Link FurtherTheory.CassonGordonTau

variable {X A G : Type} [TopologicalSpace X] [AddCommGroup A] [AddCommGroup G] {n : ℕ}

theorem generation : Generation_Stmt := by
  intro X _ _ _ d _ hX
  let H := (D X).Homology Set.univ 1
  have : Module.Finite ℤ H := Portfolio07Orientation.finiteTwist X d hX ℤ (D X) 1
  have : AddGroup.FG H := Module.Finite.iff_addGroup_fg.mp inferInstance
  let Z := relCycles (D X).boundary (twistedWithin ℤ Set.univ) (fun _ => ⊥) 1
  let j : Z →+ Cycles X := AddMonoidHom.mk' (fun x => ⟨x.val, x.prop.2⟩) (by intros; rfl)
  let f := (relClass (D X).boundary (twistedWithin ℤ Set.univ) (fun _ => ⊥) 1).toAddMonoidHom
  let a : Z →+ H₁ X := cls.comp j
  have hk : f.ker ≤ a.ker := by
    intro z hz
    obtain ⟨w,-,he⟩ := relClass_eq_zero.mp hz
    rw [Submodule.mem_bot,sub_eq_zero] at he
    exact (bounds (j z)).mpr ⟨w,he.symm⟩
  obtain ⟨r,hr⟩ := (show Function.Surjective f from relClass_surjective).hasRightInverse
  let b := f.liftOfRightInverse r hr ⟨a,hk⟩
  have hb : b.comp f = a := AddMonoidHom.liftOfRightInverse_comp _ _ _ _
  apply AddGroup.fg_of_surjective (f := b)
  intro x
  obtain ⟨z,rfl⟩ := onto x
  let c : Z := ⟨z.val, ⟨by rw [twistedWithin_univ]; trivial, z.prop⟩⟩
  exact ⟨f c,DFunLike.congr_fun hb c⟩

lemma bounded [hfg : AddGroup.FG G] (f : G →+ QZ) :
    ∃ N : ℕ, 0 < N ∧ ∀ x, N • f x = 0 := by
  classical
  have ht (x : G) : ∃ n : ℕ, 0 < n ∧ n • f x = 0 := by
    obtain ⟨q,hq⟩ : ∃ q : ℚ, (q : QZ) = f x := QuotientAddGroup.mk_surjective _
    refine ⟨q.den, q.den_pos, ?_⟩
    rw [← hq,← AddCircle.coe_nsmul,AddCircle.coe_eq_zero_iff]
    exact ⟨q.num, by rw [zsmul_one,nsmul_eq_mul,mul_comm,Rat.mul_den_eq_num]⟩
  choose D hn hd using ht
  obtain ⟨_,S,_,hS⟩ := AddGroup.fg_iff'.mp hfg
  let N := ∏ s ∈ S, D s
  refine ⟨N,Finset.prod_pos fun _ _ => hn _,?_⟩
  intro x
  have hx : x ∈ AddSubgroup.closure (S : Set G) := hS.symm ▸ AddSubgroup.mem_top x
  refine AddSubgroup.closure_induction ?_ (by simp) (fun a b _ _ ha hb => by
    rw [map_add,smul_add,ha,hb,add_zero]) (fun a _ ha => by rw [map_neg,smul_neg,ha,neg_zero]) hx
  intro a ha
  obtain ⟨k,hk⟩ := Finset.dvd_prod_of_mem D (show a ∈ S from ha)
  change (∏ a ∈ S, D a) • f a = 0
  rw [hk,mul_comm,mul_smul,hd,smul_zero]

lemma fractions [NeZero n] (f : G →+ QZ) (h : ∀ x, n • f x = 0) :
    ∃ χ : G →+ ZMod n, ∀ x, fraction n (χ x) = f x := by
  choose χ hχ using fun x => exists_fraction_eq n (h x)
  refine ⟨AddMonoidHom.mk' χ ?_,hχ⟩
  intro a b
  apply fraction_injective n
  rw [hχ,map_add,map_add,hχ,hχ]

lemma extend (u : A →+ G) (f : A →+ QZ) (hk : u.ker ≤ f.ker) :
    ∃ ψ : G →+ QZ, ∀ a, ψ (u a) = f a := by
  let g := QuotientAddGroup.lift u.ker f hk
  let e := QuotientAddGroup.quotientKerEquivRange u
  let l := g.comp e.symm.toAddMonoidHom
  obtain ⟨ψ,hψ⟩ := (Module.Baer.of_isDivisibleBy QZ).extension_property_addMonoidHom
    u.range.subtype Subtype.val_injective l
  refine ⟨ψ,fun y => ?_⟩
  have eq := DFunLike.congr_fun hψ (e (QuotientAddGroup.mk y))
  change ψ (u y) = g (e.symm (e (QuotientAddGroup.mk y))) at eq
  rw [e.symm_apply_apply] at eq
  exact eq

theorem primary : Primary_Stmt := by
  intro A G _ _ _ _ u t μ ht m χ hk
  let f := (fraction (3^m)).comp χ
  obtain ⟨g,hg⟩ := extend u f (by
    intro x hx
    change fraction (3^m) (χ x) = 0
    rw [show χ x = 0 from hk hx,map_zero])
  let v : G →+ QZ := AddMonoidHom.mk' (fun x => g x - t x • g μ)
    (by intro a b; rw [map_add,map_add,add_smul]; abel)
  have hv (a : A) : v (u a) = f a := by
    have h : Nat.card A • t (u a) = 0 := by rw [← map_nsmul,← map_nsmul,killed,map_zero,map_zero]
    have h' : t (u a) = 0 := (smul_eq_zero.mp h).resolve_left Nat.card_pos.ne'
    change g _ - t _ • _ = _
    rw [h',zero_smul,sub_zero,hg]
  obtain ⟨N,hN,hvN⟩ := bounded v
  obtain ⟨e,r,hr,hNr⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN.ne' 3 (by decide)
  obtain ⟨a,b,hab⟩ := ((Nat.prime_three.coprime_iff_not_dvd.mpr hr).pow_left m).isCoprime
  let w := (b * (r:ℤ)) • v
  have hw (x : G) : 3^(m+e) • w x = 0 := by
    rw [pow_add,mul_smul]
    change _ • (_ • (b * (r:ℤ)) • v x) = _
    rw [mul_smul, smul_comm (3^e:ℕ) b, natCast_zsmul, ← mul_smul, ← hNr,hvN,smul_zero,smul_zero]
  obtain ⟨ψ,hψ⟩ := fractions w hw
  refine ⟨m+e,ψ,Nat.le_add_right _ _,?_,?_⟩
  · apply fraction_injective (3^(m+e))
    rw [hψ,map_zero]
    change (b * (r:ℤ)) • (g μ - t μ • g μ) = 0
    rw [ht,one_smul,sub_self,smul_zero]
  intro x
  rw [hψ]
  change (b * (r:ℤ)) • v (u x) = f x
  rw [hv]
  have h : (3^m : ℕ) • f x = 0 := by
    change (3^m : ℕ) • fraction (3^m) (χ x) = 0
    rw [← map_nsmul, nsmul_eq_mul,ZMod.natCast_self,zero_mul,map_zero]
  have he := congrArg (fun z : ℤ => z • f x) hab
  rw [add_smul,mul_smul,natCast_zsmul,h,smul_zero,zero_add,one_smul] at he
  exact he

-- The basic edge closure and integral lifting construction from Portfolio07Half.
/-- Closing edges by paths to a common point gives a retraction onto cycles. -/
private lemma project [PathConnectedSpace X] :
    ∃ π : TwistedChains X ℤ 1 →ₗ[ℤ] Cycles X, ∀ z : Cycles X, π z.val = z := by
  let b := Classical.arbitrary X
  let P (x : X) : TwistedChains X ℤ 1 := single (Hurewicz.pathSimplex
    (PathConnectedSpace.somePath b x)) 1
  let R : TwistedChains X ℤ 0 →ₗ[ℤ] TwistedChains X ℤ 1 :=
    linearCombination ℤ (fun σ => P (σ (simplexVertex 0)))
  let J : TwistedChains X ℤ 1 →ₗ[ℤ] TwistedChains X ℤ 1 :=
    LinearMap.id - R.comp ((D X).boundary 0)
  have hJ : ∀ c, J c ∈ Cycles X := by
    intro c
    induction c using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact zero_mem _
    | add u v hu hv => rw [map_add]; exact add_mem hu hv
    | single σ a =>
      rw [← smul_single_one σ a, map_smul]
      apply Submodule.smul_mem
      simp only [LinearMap.mem_ker, J, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
      rw [map_sub, EdgeTwist.boundary_single_ends]
      have hterm (x : X) : (D X).boundary 0 (P x) =
          single (ContinuousMap.const _ x) 1 - single (ContinuousMap.const _ b) 1 :=
        trivial_boundary_pathSimplex _
      have hu : ((D X).val σ : ℤ) = 1 := rfl
      rw [hu, one_smul, map_sub, map_sub]
      simp only [R, linearCombination_single, one_smul, ContinuousMap.const_apply, hterm]
      abel
  refine ⟨J.codRestrict _ hJ, fun z => Subtype.ext ?_⟩
  change z.val - R ((D X).boundary 0 z.val) = _
  rw [show (D X).boundary 0 z.val = 0 from z.prop, map_zero, sub_zero]

/-- An integral lift of the chosen one-cocycle modulo n. -/
private lemma lift [PathConnectedSpace X] [NeZero n] (χ : H₁ X →+ ZMod n) :
    ∃ g : SingularSimplex X 1 → ℤ,
      ∀ z : Cycles X, ((linearCombination ℤ g z.val : ℤ) : ZMod n) = χ (cls z) := by
  obtain ⟨π,hπ⟩ := project (X := X)
  let f := χ.comp (cls.comp π.toAddMonoidHom)
  let g (σ : SingularSimplex X 1) : ℤ := (f (single σ 1)).val
  have h : ∀ c, ((linearCombination ℤ g c : ℤ) : ZMod n) = f c := by
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, Int.cast_add, map_add, ha, hb]
    | single σ a =>
      rw [← smul_single_one σ a, map_zsmul, map_zsmul, linearCombination_single, one_smul]
      simp [zsmul_eq_mul, g]
  exact ⟨g, fun z => (h _).trans (congrArg (fun y => χ (cls y)) (hπ z))⟩

lemma bockstein [PathConnectedSpace X] [NeZero n] (χ : H₁ X →+ ZMod n) :
    ∃ (g : SingularSimplex X 1 → ℤ) (η : SingularSimplex X 2 → ℤ),
      (D X).coboundary 2 η = 0 ∧ (D X).coboundary 1 g = (n : ℤ) • η ∧
      ∀ z : Cycles X, ((linearCombination ℤ g z.val : ℤ) : ZMod n) = χ (cls z) := by
  obtain ⟨g, hg⟩ := lift χ
  have hd (σ : SingularSimplex X 2) : (n : ℤ) ∣ (D X).coboundary 1 g σ := by
    let z : Cycles X := ⟨(D X).boundary 1 (single σ 1), (D X).boundary_boundary _⟩
    have hz : cls z = 0 := (bounds z).mpr ⟨single σ 1, rfl⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change ((linearCombination ℤ g z.val : ℤ) : ZMod n) = 0
    rw [hg, hz, map_zero]
  choose η hη using hd
  have he : (D X).coboundary 1 g = (n : ℤ) • η := funext hη
  have hc : (D X).coboundary 2 η = 0 := by
    have hh := (D X).coboundary_coboundary g
    rw [he, map_smul] at hh
    exact (smul_eq_zero.mp hh).resolve_left (Int.natCast_ne_zero.mpr (NeZero.ne n))
  exact ⟨g,η,hc,he,hg⟩

lemma separated {G : Type} [AddCommGroup G] [Finite G] (x : G)
    (h : ∀ (r : ℕ) [NeZero r] (χ : G →+ ZMod r), χ x = 0) : x = 0 := by
  obtain ⟨ι,_,l,hl,⟨u⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  apply u.injective
  rw [map_zero]
  apply DirectSum.ext_component ℤ
  intro j
  rw [map_zero]
  have : NeZero (l j) := ⟨by have := hl j; omega⟩
  exact h _ ((DirectSum.component ℤ ι (fun a => ZMod (l a)) j).toAddMonoidHom.comp u.toAddMonoidHom)

lemma finiteExtend [AddGroup.FG G] (u : A →+ G) (f : A →+ QZ) (hk : u.ker ≤ f.ker) :
    ∃ (r : ℕ) (_ : NeZero r) (χ : G →+ ZMod r), ∀ x, fraction r (χ (u x)) = f x := by
  obtain ⟨ψ,hψ⟩ := extend u f hk
  obtain ⟨r,hr,hψr⟩ := bounded ψ
  have : NeZero r := ⟨hr.ne'⟩
  obtain ⟨χ,hχ⟩ := fractions ψ hψr
  exact ⟨r,inferInstance,χ,fun x => (hχ _).trans (hψ x)⟩

lemma torsionCap {ν : TwistedChains X ℤ 3} (hd : (D X).boundary 2 ν = 0)
    {g : SingularSimplex X 1 → ℤ} {η : SingularSimplex X 2 → ℤ}
    (hg : (D X).coboundary 1 g = (n:ℤ) • η) (hη : (D X).coboundary 2 η = 0) :
    n • cls (⟨capOne η ν,capCycle hd hη⟩ : Cycles X) = 0 := by
  rw [← map_nsmul,bounds]
  refine ⟨(D X).cap (show 1 + 2 = 3 from rfl) g ν,?_⟩
  rw [EdgeTwist.boundary_cap]
  change _ = n • capOne η ν
  simp only [D,hd,EdgeTwist.trivial_inv,hg,map_zero,sub_eq_add_neg,zero_add,pow_one,neg_one_smul,neg_neg,map_nsmul,LinearMap.smul_apply,natCast_zsmul,capOne]

lemma linkOfCharacter {ν : TwistedChains X ℤ 3} (hd : (D X).boundary 2 ν = 0)
    {i : A →+ H₁ X} (hi : Marks i) {l : A →+ A →+ QZ} (hl : Geometric ν i l)
    [NeZero n] {g : SingularSimplex X 1 → ℤ} {η : SingularSimplex X 2 → ℤ}
    (hg : (D X).coboundary 1 g = (n:ℤ) • η) (hη : (D X).coboundary 2 η = 0)
    (f : A →+ QZ) (hf : ∀ a, ∀ z : Cycles X, cls z = i a → value n g z.val = f a) :
    ∃ a, i a = cls (⟨capOne η ν,capCycle hd hη⟩ : Cycles X) ∧ l a = f := by
  obtain ⟨a,ha⟩ := hi.2 n (NeZero.pos n) _ (torsionCap hd hg hη)
  refine ⟨a,ha,AddMonoidHom.ext fun x => ?_⟩
  obtain ⟨z,hz⟩ := onto (i x)
  exact (hl.2.2 a x n (NeZero.pos n) g ⟨η,hη,hg,_,rfl,ha.symm⟩ z hz).trans (hf x z hz)

theorem perfect : Perfect_Stmt := by
  intro X _ _ _ _ ν hν A _ _ i hi l hl
  have : AddGroup.FG (H₁ X) := generation X 3 hν.1
  obtain ⟨b,-,hs,hb⟩ := linking X ν hν A i
  have symm : ∀ x y, l x y = l y x := by rw [hb l hl]; exact hs
  have ontoL : Function.Surjective l := by
    intro f
    have hi' : i.ker ≤ f.ker := by rw [i.ker_eq_bot hi.1]; exact bot_le
    obtain ⟨r,_,χ,hχ⟩ := finiteExtend i f hi'
    obtain ⟨g,η,hη,hg,he⟩ := bockstein χ
    obtain ⟨x,-,hx⟩ := linkOfCharacter hν.2.2.1 hi hl hg hη f (by
      intro a z hz
      rw [← hχ, ← hz, ← he, fraction_apply]
      rfl)
    exact ⟨x,hx⟩
  refine ⟨⟨(injective_iff_map_eq_zero l).mpr ?_,ontoL⟩,symm⟩
  intro x hx
  apply separated
  intro r _ χ
  obtain ⟨y,hy⟩ := ontoL ((fraction r).comp χ)
  apply fraction_injective r
  change ((fraction r).comp χ) x = _
  rw [← hy,symm,hx,AddMonoidHom.zero_apply,map_zero]

/-- Size estimate for the dual, via the injective rational subgroup of the circle. -/
lemma dualSize (A : Type) [AddCommGroup A] [Finite A] :
    Finite (A →+ QZ) ∧ Nat.card (A →+ QZ) ≤ Nat.card A := by
  classical
  let _ := Fintype.ofFinite A
  let E : (A →+ QZ) → AddChar A ℂ := fun f =>
    { toFun := fun a => (AddCircle.toCircle (fromQ (f a)) : ℂ)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun a b => by simp [AddCircle.toCircle_add] }
  have hE : Function.Injective E := fun f g hfg => AddMonoidHom.ext fun a =>
    fromQ_inj (AddCircle.injective_toCircle one_ne_zero
      (Circle.coe_injective (DFunLike.congr_fun hfg a)))
  refine ⟨Finite.of_injective E hE, (Nat.card_le_card_of_injective E hE).trans ?_⟩
  rw [Nat.card_eq_fintype_card, AddChar.card_eq, Nat.card_eq_fintype_card]

end Frontier.Portfolio08Extension
