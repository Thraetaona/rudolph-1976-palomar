module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Frontier.RudolphReal.Statements
public import Frontier.RudolphRefined.Proofs
public import Frontier.RudolphLaurentDual.Proofs
public import Frontier.RudolphSchreier.Proofs
public import Frontier.RudolphResidue.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphReal
open Frontier.RudolphSingular Frontier.RudolphSpace Frontier.RudolphCharacters
  Frontier.RudolphLift Frontier.RudolphTransport Frontier.RudolphTower Frontier.RudolphWedge
open LaurentPolynomial
noncomputable section
variable {D : Type} [AddGroup D]
private abbrev V (D : Type) [AddGroup D] := Module.Dual ℝ (D →+ ℝ)

private def ev : D →+ V D :=
  AddMonoidHom.mk' (fun d => { toFun := fun χ => χ d
                               map_add' := fun _ _ => rfl
                               map_smul' := fun _ _ => rfl } : D → V D)
    (fun a b => LinearMap.ext fun χ => map_add χ a b)

private def shift (R : ℤ → D →+ D) (n : ℤ) : Module.End ℝ (V D) :=
  (show Module.End ℝ (D →+ ℝ) from
    { toFun := fun χ => χ.comp (R n)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).dualMap

private theorem fd (M : Type) [AddCommGroup M] [Module ℝ M] [Module.Finite ℝ M] :
    Module.Finite ℝ (Module.Dual ℝ M) := by infer_instance

private theorem enough (R : ℤ → D →+ D) (S : Set D) (fin : S.Finite)
    (gen : AddSubgroup.closure {x | ∃ s ∈ S, ∃ z : ℤ, x = R z s} = ⊤)
    (p : ℕ) [Fact p.Prime] [Finite (D →+ ZMod p)]
    [Module (LaurentPolynomial ℝ) (V D)] [IsScalarTower ℝ (LaurentPolynomial ℝ) (V D)]
    (step : ∀ n x, T (R := ℝ) n • ev x = ev (R n x)) : Module.Finite ℝ (D →+ ℝ) := by
  let B := Submodule.span (LaurentPolynomial ℝ) (ev '' S)
  have inB (x : D) : ev x ∈ B := by
    have h : x ∈ AddSubgroup.closure {x | ∃ s ∈ S, ∃ z : ℤ, x = R z s} := by
      rw [gen]; trivial
    induction h using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨s,hs,n,rfl⟩ := hy
      rw [← step]
      exact B.smul_mem _ (Submodule.subset_span ⟨s,hs,rfl⟩)
    | zero => rw [map_zero]; exact B.zero_mem
    | add x y _ _ h k => rw [map_add]; exact B.add_mem h k
    | neg x _ h => rw [map_neg]; exact B.neg_mem h
  let a := ev.codRestrict B inB
  have : Module.Finite (LaurentPolynomial ℝ) ↥B :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span (fin.image ev))
  have dim : Module.Finite ℝ ↥B := by
    refine RudolphLaurentDual.finite ↥B ?_
    intro f
    have hz := RudolphResidue.vanish p R S fin gen (f.toAddMonoidHom.comp a) (by
      intro n x
      have h : a (R n x) = T (R := ℝ) n • a x := Subtype.ext (step _ _).symm
      exact (congrArg f h).trans (map_smul f _ _))
    apply LinearMap.ext
    rintro ⟨v,hv⟩
    change f ⟨v,hv⟩ = 0
    induction hv using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨s,_,rfl⟩ := hy
      exact DFunLike.congr_fun hz s
    | zero => exact map_zero f
    | add x y hx hy h k =>
      exact (map_add f ⟨x,hx⟩ ⟨y,hy⟩).trans ((congrArg₂ (· + ·) h k).trans (zero_add _))
    | smul r x hx h => exact (map_smul f r ⟨x,hx⟩).trans ((congrArg (r • ·) h).trans (smul_zero _))
  let F : (D →+ ℝ) →ₗ[ℝ] Module.Dual ℝ B :=
    LinearMap.mk₂ ℝ (fun χ v => v.val χ) (fun χ ψ v => map_add v.val χ ψ)
      (fun r χ v => map_smul v.val r χ) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  have : Module.Finite ℝ (Module.Dual ℝ B) := fd ↥B
  apply Module.Finite.of_injective F
  intro χ ψ h
  exact AddMonoidHom.ext fun x => DFunLike.congr_fun h (a x)

private theorem bound (R : ℤ → D →+ D) (S : Set D) (fin : S.Finite)
    (gen : AddSubgroup.closure {x | ∃ s ∈ S, ∃ z : ℤ, x = R z s} = ⊤)
    (hz : ∀ x, R 0 x = x) (hm : ∀ u v x, R u (R v x) = R (u+v) x)
    (p : ℕ) [Fact p.Prime] [Finite (D →+ ZMod p)] : Module.Finite ℝ (D →+ ℝ) := by
  let F : LaurentPolynomial ℝ →ₐ[ℝ] Module.End ℝ (V D) :=
    AddMonoidAlgebra.lift ℝ (Module.End ℝ (V D)) ℤ {
      toFun := fun n => shift R n.toAdd
      map_one' := by
        apply LinearMap.ext
        intro v
        apply LinearMap.ext
        intro χ
        change v (χ.comp (R 0)) = v χ
        exact congrArg v (AddMonoidHom.ext fun x => congrArg χ (hz x))
      map_mul' := by
        intro u v
        apply LinearMap.ext
        intro m
        apply LinearMap.ext
        intro χ
        change m (χ.comp (R (u.toAdd+v.toAdd))) = m ((χ.comp (R u.toAdd)).comp (R v.toAdd))
        exact congrArg m (AddMonoidHom.ext fun x => congrArg χ (hm _ _ x).symm) }
  let _ : Module (LaurentPolynomial ℝ) (V D) := Module.compHom (V D) F.toRingHom
  have : IsScalarTower ℝ (LaurentPolynomial ℝ) (V D) := by
    apply IsScalarTower.of_algebraMap_smul
    intro r v
    change F (algebraMap ℝ _ r) v = r • v
    rw [AlgHom.commutes]
    rfl
  refine enough R S fin gen p ?_
  intro n x
  change F (T n) (ev x) = ev (R n x)
  unfold F; rw [T,AddMonoidAlgebra.lift_single,one_smul]
  rfl

theorem kernel : Kernel_Stmt := by
  intro P G _ _ _ π l _ t one p _ _
  let R (z : ℤ) : π.ker →+ π.ker :=
    AddMonoidHom.mk' (fun x => ⟨z • t + x.val - z • t,by
      rw [AddMonoidHom.mem_ker,map_sub,map_add,
        show π x.val = 0 from x.property,add_zero,sub_self]⟩) (by
      intro a b
      apply Subtype.ext
      change z • t + (a.val+b.val) - z • t =
        (z • t + a.val - z • t) + (z • t + b.val - z • t)
      simp only [sub_eq_add_neg,add_assoc,neg_add_cancel_left])
  obtain ⟨S,hS,gen⟩ := RudolphSchreier.generate π l t one
  refine bound R S hS ?_ ?_ ?_ p
  · rw [← gen]
    congr 1
    ext x
    exact ⟨fun ⟨s,hs,z,h⟩ => ⟨s,hs,z,congrArg Subtype.val h⟩,
      fun ⟨s,hs,z,h⟩ => ⟨s,hs,z,Subtype.ext h⟩⟩
  · intro x
    apply Subtype.ext
    change (0 : ℤ) • t + x.val - (0 : ℤ) • t = x.val
    rw [zero_zsmul,zero_add,sub_zero]
  · intro u v x
    apply Subtype.ext
    change u • t + (v • t + x.val - v • t) - u • t = (u+v) • t + x.val - (u+v) • t
    simp only [add_zsmul,sub_eq_add_neg,neg_add_rev,add_assoc]

variable {X : Type} [TopologicalSpace X] {x y z b : X}

private theorem reps (a : Travel b) : ∃ p, cls p = a := by
  obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective a.toMul.unop.toPath
  exact ⟨p,congrArg (fun w => Additive.ofMul (MulOpposite.op (FundamentalGroup.fromPath w))) hp⟩

private theorem byLoops {D : Type} [AddGroup D] (f : Path b b → D)
    (well : ∀ p q, cls p = cls q → f p = f q)
    (add : ∀ p q, f (p.trans q) = f p + f q) :
    ∃ e : Travel b →+ D, ∀ p, e (cls p) = f p := by
  choose r hr using (reps (b := b))
  have e (p : Path b b) := well _ p (hr (cls p))
  refine ⟨AddMonoidHom.mk' (fun a => f (r a)) ?_,e⟩
  intro a c
  have h : cls ((r a).trans (r c)) = a+c := congrArg₂ (· + ·) (hr a) (hr c)
  exact (well _ _ ((hr _).trans h.symm)).trans (add _ _)

-- The three spoke identities follow the original singular realization calculation.
private theorem asPaths (s : ∀ a : X, Path b a) (p : Path x y) :
    label s p.toContinuousMap = cls (((s x).trans p).trans (s y).symm) := by
  cases p with
  | mk f a c => subst x; subst y; rfl

private theorem edgeClass (s : ∀ a : X, Path b a) (h : s b = Path.refl b)
    (p : Path b b) : label s p.toContinuousMap = cls p := by
  rw [asPaths,h]
  unfold cls
  change Additive.ofMul (MulOpposite.op (FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk _))) = _
  rw [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_refl,Path.Homotopic.Quotient.refl_trans]
  change Additive.ofMul (MulOpposite.op (FundamentalGroup.fromPath
    ((Path.Homotopic.Quotient.mk p).trans (.refl b)))) = _
  rw [Path.Homotopic.Quotient.trans_refl]

private theorem labAdd (s : ∀ a : X, Path b a) (p : Path x y) (q : Path y z)
    (r : Path x z) (e : (p.trans q).Homotopic r) :
    label s p.toContinuousMap + label s q.toContinuousMap = label s r.toContinuousMap := by
  rw [asPaths,asPaths,asPaths]
  let L := ((s x).trans p).trans (s y).symm
  let K := ((s y).trans q).trans (s z).symm
  let M := ((s x).trans r).trans (s z).symm
  suffices h : Path.Homotopic.Quotient.mk (L.trans K) = Path.Homotopic.Quotient.mk M from
    congrArg (fun w => Additive.ofMul (MulOpposite.op (FundamentalGroup.fromPath w))) h
  have eq := Path.Homotopic.Quotient.eq.mpr e
  dsimp [L,K,M]
  rw [← eq]
  simp only [Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (s y)).symm,
    Path.Homotopic.Quotient.symm_trans,Path.Homotopic.Quotient.refl_trans]

private theorem faceLaw (s : ∀ a : X, Path b a) (f : Tri X) :
    label s (e01 f) + label s (e12 f) = label s (e02 f) :=
  labAdd s (raw (e01 f)) (raw (e12 f)) (raw (e02 f))
    ((fill _ _ _).mpr ⟨f,rfl,rfl,rfl⟩)

private theorem sumPath (u : closed X) (q : Path x y) (r : Path y z) (s : Path x z)
    (h : (q.trans r).Homotopic s) :
    u.val q.toContinuousMap + u.val r.toContinuousMap = u.val s.toContinuousMap := by
  obtain ⟨f,hq,hr,hs⟩ := (fill _ _ _).mp h
  rw [← hq,← hr,← hs]
  exact u.property f

private theorem addPath (u : closed X) (q : Path x y) (r : Path y z) :
    u.val (q.trans r).toContinuousMap = u.val q.toContinuousMap + u.val r.toContinuousMap :=
  (sumPath u q r _ (.refl _)).symm

private theorem idle (u : closed X) (a : X) : u.val (Path.refl a).toContinuousMap = 0 :=
  add_left_cancel ((sumPath u (Path.refl a) _ _ (.refl_trans (Path.refl a))).trans
    (add_zero _).symm)

private theorem inverse (u : closed X) (q : Path x y) :
    u.val q.symm.toContinuousMap = -u.val q.toContinuousMap :=
  eq_neg_of_add_eq_zero_left ((sumPath u _ _ _ (.trans_symm q)).trans (idle u x) |>.symm
    |>.trans (add_comm _ _) |>.symm)

private theorem factor {D : Type} [AddGroup D] (i : Travel b ≃+ D) (u : closed X) :
    ∃ L : (D →+ ℝ),
      ∀ q : Path b b, L (i (cls q)) = u.val q.toContinuousMap := by
  obtain ⟨χ,hχ⟩ := byLoops (fun q : Path b b => u.val q.toContinuousMap) (by
    intro q r h
    have k : q.Homotopic r := Path.Homotopic.Quotient.eq.mp
      (congrArg (fun g : Travel b => g.toMul.unop.toPath) h)
    have e := sumPath u _ _ _ ((Path.Homotopic.refl_trans q).trans k)
    rwa [idle,zero_add] at e) (addPath u)
  refine ⟨χ.comp i.symm.toAddMonoidHom,fun q => ?_⟩
  change χ (i.symm (i _)) = _
  rw [i.symm_apply_apply,hχ]

private theorem spanLoops {D : Type} [AddGroup D] (i : Travel b ≃+ D) (v : D) :
    ∃ q : Path b b, i (cls q) = v := by
  obtain ⟨q,hq⟩ := reps (i.symm v)
  exact ⟨q,(congrArg i hq).trans (i.apply_symm_apply _)⟩

theorem iso [PathConnectedSpace X] {D : Type} [AddGroup D] (i : Travel b ≃+ D) :
    ∃ e : H1 X ≃ₗ[ℝ] (D →+ ℝ),
      ∀ (u : closed X) (q : Path b b),
        e (Submodule.Quotient.mk u) (i (cls q)) = u.val q.toContinuousMap := by
  classical
  choose L hL using (factor i)
  let f : closed X →ₗ[ℝ] (D →+ ℝ) :=
    { toFun := L
      map_add' := by
        intro a c
        apply AddMonoidHom.ext
        intro v
        obtain ⟨q,rfl⟩ := spanLoops i v
        exact (hL _ q).trans (congrArg₂ (· + ·) (hL a q).symm (hL c q).symm)
      map_smul' := by
        intro r a
        apply AddMonoidHom.ext
        intro v
        obtain ⟨q,rfl⟩ := spanLoops i v
        exact (hL _ q).trans (congrArg (r • ·) (hL a q).symm) }
  let s (x : X) := if h : b = x then (Path.refl b).cast rfl h.symm
    else PathConnectedSpace.somePath b x
  have hs : s b = Path.refl b := by simp [s]
  have sur : Function.Surjective f := by
    intro g
    let χ := g.comp i.toAddMonoidHom
    let u : closed X := ⟨χ ∘ label s,fun d => (map_add χ _ _).symm.trans
      (congrArg χ (faceLaw s d))⟩
    refine ⟨u,AddMonoidHom.ext fun v => ?_⟩
    obtain ⟨q,rfl⟩ := spanLoops i v
    exact (hL u q).trans (congrArg χ (edgeClass s hs q))
  have ker : coboundary X = LinearMap.ker f := by
    ext u
    rw [LinearMap.mem_ker]
    constructor
    · rintro ⟨v,hv⟩
      apply AddMonoidHom.ext
      intro c
      obtain ⟨q,rfl⟩ := spanLoops i c
      refine (hL _ _).trans ((hv _).trans ?_)
      change v (q 1) - v (q 0) = 0
      rw [q.target,q.source,sub_self]
    · intro h
      refine ⟨fun a => u.val (s a).toContinuousMap,fun e => ?_⟩
      let q := ((s _).trans (raw e)).trans (s _).symm
      have hz : u.val q.toContinuousMap = 0 := (hL u q).symm.trans
        (DFunLike.congr_fun h _)
      dsimp [q] at hz
      rw [addPath,addPath,inverse,← sub_eq_add_neg,sub_eq_zero] at hz
      exact eq_sub_of_add_eq ((add_comm _ _).trans hz)
  refine ⟨(Submodule.quotEquivOfEq _ _ ker).trans (f.quotKerEquivOfSurjective sur),?_⟩
  intro u q
  rw [LinearEquiv.trans_apply,Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  exact hL u q

theorem pairing : Pairing_Stmt := by
  intro X G _ _ _ x π W R
  have := R.connected
  obtain ⟨i,hi⟩ := RudolphPeriods.loops R
  obtain ⟨e,he⟩ := iso i
  exact ⟨e,fun z q g h =>
    (congrArg (⇑(e (Submodule.Quotient.mk z)))
      (show g = i (cls q) from Subtype.ext (h.trans (hi q).symm))).trans (he z q)⟩

private theorem instances {D : Type} [AddGroup D] (p : ℕ) [Fact p.Prime]
    [Finite (D →+ ZMod p)] (T : values D p ≃ₗ[ZMod p] values D p) (M s : ℕ) :
    Finite (↥(values D p) × ↥(center T M s)) := by
  have : Finite ↥(values D p) := by infer_instance
  have : Finite (↥(values D p) →+ ZMod p) :=
    Finite.of_injective (fun f : values D p →+ ZMod p => ⇑f) DFunLike.coe_injective
  have : Finite ↥(center T M s) := by unfold center Form; infer_instance
  infer_instance

private theorem lift {X G : Type} [TopologicalSpace X] [AddGroup G] [TopologicalSpace G]
    {x : X} [AddGroup.FG (Travel x)] {π : Travel x →+ G} {W : FiberBundleCore X X G}
    (R : Regular π W) (l : G →+ ℤ) [Finite l.ker] (t : Travel x)
    (one : l (π t) = 1) (p : ℕ) [Fact p.Prime] [Finite (π.ker →+ ZMod p)] :
    Module.Finite ℝ (π.ker →+ ℝ) ∧ Module.Finite ℝ (H1 W.TotalSpace) := by
  have dim := kernel π l t one p
  obtain ⟨e,_⟩ := pairing R
  exact ⟨dim,Module.Finite.of_injective e.toLinearMap e.injective⟩

theorem real : Real_Stmt :=
  @fun _ _ _ _ ρ t _ m p _ T M s U B H ex =>
    let _ := H.add
    let _ := H.top
    let _ : Finite (ρ.ker →+ ZMod p) := RudolphApply.finite ρ t m
    let _ := instances p T M s
    let _ : Finite H.l.ker := Finite.of_equiv _ H.e.symm
    let _ := (RudolphRefined.refined m p T M s U B H ex).1
    lift H.reg H.l t ((H.over t).trans m.one) p

end
end Frontier.RudolphReal
