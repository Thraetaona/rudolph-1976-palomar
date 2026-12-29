module

public import Frontier.RudolphPeriods.Statements
public import Frontier.RudolphZZZZZApply.Proofs
public import Frontier.RudolphZZSingular.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphPeriods
open Frontier.RudolphSingular Frontier.RudolphSpace Frontier.RudolphCharacters
  Frontier.RudolphLift Frontier.RudolphTransport
noncomputable section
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

theorem loops : Loops_Stmt := by
  intro Y A _ _ _ a ρ Z R
  let o : Z.TotalSpace := ⟨a,(0 : A)⟩
  let F : C(Z.TotalSpace,Y) := ⟨_,R.cover.continuous⟩
  have mem (q : Path o o) : ρ (cls (q.map R.cover.continuous)) = 0 := by
    obtain ⟨r,hr⟩ := R.monodromy (q.map R.cover.continuous) 0
    have eq := R.cover.eq_of_comp_eq r.continuous q.continuous (funext hr) 0
      (r.source.trans q.source.symm)
    have h := r.target.symm.trans ((congrFun eq 1).trans q.target)
    exact (zero_add _).symm.trans (congrArg (fun u : Z.TotalSpace => (u.snd : A)) h)
  let f (q : Path o o) : ρ.ker := ⟨_,mem q⟩
  have eq (p q : Path o o) : cls p = cls q ↔ f p = f q := by
    constructor
    · intro h
      apply Subtype.ext
      have e := congrArg (fun g : Travel o => g.toMul.unop.toPath) h
      exact congrArg (fun w => Additive.ofMul (MulOpposite.op (FundamentalGroup.fromPath w)))
        (congrArg (fun w => Path.Homotopic.Quotient.map w F) e)
    · intro h
      have e := congrArg (fun g : ρ.ker => g.val.toMul.unop.toPath) h
      exact congrArg (fun w => Additive.ofMul (MulOpposite.op (FundamentalGroup.fromPath w)))
        (R.cover.injective_path_homotopic_map o o e)
  obtain ⟨i,hi⟩ := byLoops f (fun p q => (eq p q).mp) (by
    intro p q
    apply Subtype.ext
    change cls ((p.trans q).map R.cover.continuous) = _
    rw [Path.map_trans]; rfl)
  have inj : Function.Injective i := by
    intro a b
    obtain ⟨p,rfl⟩ := reps a
    obtain ⟨q,rfl⟩ := reps b
    rw [hi,hi]
    exact (eq p q).mpr
  have sur : Function.Surjective i := by
    intro g
    obtain ⟨p,hp⟩ := reps g.val
    have hd : transport ρ p 0 = 0 := (zero_add _).trans ((congrArg ρ hp).trans g.property)
    have hl := R.monodromy p 0
    rw [hd] at hl
    obtain ⟨q,hq⟩ := hl
    refine ⟨cls q,(hi q).trans (Subtype.ext ?_)⟩
    exact (congrArg cls (show q.map R.cover.continuous = p from Path.ext (funext hq))).trans hp
  exact ⟨AddEquiv.ofBijective i ⟨inj,sur⟩,fun q => congrArg Subtype.val (hi q)⟩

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

variable {p : ℕ}

private theorem sumPath (u : closed X p) (q : Path x y) (r : Path y z) (s : Path x z)
    (h : (q.trans r).Homotopic s) :
    u.val q.toContinuousMap + u.val r.toContinuousMap = u.val s.toContinuousMap := by
  obtain ⟨f,hq,hr,hs⟩ := (fill _ _ _).mp h
  rw [← hq,← hr,← hs]
  exact u.property f

private theorem addPath (u : closed X p) (q : Path x y) (r : Path y z) :
    u.val (q.trans r).toContinuousMap = u.val q.toContinuousMap + u.val r.toContinuousMap :=
  (sumPath u q r _ (.refl _)).symm

private theorem idle (u : closed X p) (a : X) : u.val (Path.refl a).toContinuousMap = 0 :=
  add_left_cancel ((sumPath u (Path.refl a) _ _ (.refl_trans (Path.refl a))).trans
    (add_zero _).symm)

private theorem inverse (u : closed X p) (q : Path x y) :
    u.val q.symm.toContinuousMap = -u.val q.toContinuousMap :=
  eq_neg_of_add_eq_zero_left ((sumPath u _ _ _ (.trans_symm q)).trans (idle u x) |>.symm
    |>.trans (add_comm _ _) |>.symm)

private theorem factor {D : Type} [AddGroup D] (i : Travel b ≃+ D) (u : closed X p) :
    ∃ L : Module.Dual (ZMod p) (values D p),
      ∀ q : Path b b, L (abelian _ p (i (cls q))) = u.val q.toContinuousMap := by
  obtain ⟨χ,hχ⟩ := byLoops (fun q : Path b b => u.val q.toContinuousMap) (by
    intro q r h
    have k : q.Homotopic r := Path.Homotopic.Quotient.eq.mp
      (congrArg (fun g : Travel b => g.toMul.unop.toPath) h)
    have e := sumPath u _ _ _ ((Path.Homotopic.refl_trans q).trans k)
    rwa [idle,zero_add] at e) (addPath u)
  obtain ⟨L,hL,_⟩ := (universal D p).2 (ZMod p) (χ.comp i.symm.toAddMonoidHom)
    (fun _ _ h => h (AddMonoidHom.id _))
  refine ⟨L,fun q => (hL _).trans ?_⟩
  change χ (i.symm (i _)) = _
  rw [i.symm_apply_apply,hχ]

private theorem spanLoops {D : Type} [AddGroup D] (i : Travel b ≃+ D) (v : values D p) :
    ∃ q : Path b b, abelian _ p (i (cls q)) = v := by
  obtain ⟨g,rfl⟩ := (universal D p).1 v
  obtain ⟨q,hq⟩ := reps (i.symm g)
  exact ⟨q,congrArg _ ((congrArg i hq).trans (i.apply_symm_apply _))⟩

theorem iso [PathConnectedSpace X] {D : Type} [AddGroup D] (i : Travel b ≃+ D) (p : ℕ) :
    ∃ e : H1 X p ≃ₗ[ZMod p] Module.Dual (ZMod p) (values D p),
      ∀ (u : closed X p) (q : Path b b),
        e (Submodule.Quotient.mk u) (abelian _ p (i (cls q))) = u.val q.toContinuousMap := by
  classical
  choose L hL using (factor (p := p) i)
  let f : closed X p →ₗ[ZMod p] Module.Dual (ZMod p) (values D p) :=
    { toFun := L
      map_add' := by
        intro a c
        apply LinearMap.ext
        intro v
        obtain ⟨q,rfl⟩ := spanLoops i v
        exact (hL _ q).trans (congrArg₂ (· + ·) (hL a q).symm (hL c q).symm)
      map_smul' := by
        intro r a
        apply LinearMap.ext
        intro v
        obtain ⟨q,rfl⟩ := spanLoops i v
        exact (hL _ q).trans (congrArg (r • ·) (hL a q).symm) }
  let s (x : X) := if h : b = x then (Path.refl b).cast rfl h.symm
    else PathConnectedSpace.somePath b x
  have hs : s b = Path.refl b := by simp [s]
  have sur : Function.Surjective f := by
    intro g
    let χ := g.toAddMonoidHom.comp ((abelian D p).comp i.toAddMonoidHom)
    let u : closed X p := ⟨χ ∘ label s,fun d => (map_add χ _ _).symm.trans
      (congrArg χ (faceLaw s d))⟩
    refine ⟨u,LinearMap.ext fun v => ?_⟩
    obtain ⟨q,rfl⟩ := spanLoops i v
    exact (hL u q).trans (congrArg χ (edgeClass s hs q))
  have ker : coboundary X p = LinearMap.ker f := by
    ext u
    rw [LinearMap.mem_ker]
    constructor
    · rintro ⟨v,hv⟩
      apply LinearMap.ext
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

theorem compare : Compare_Stmt := by
  intro Y _ a ρ Z R p
  let o : Z.TotalSpace := ⟨a,(0 : ℤ)⟩
  let := R.connected
  obtain ⟨i,hi⟩ := loops R
  obtain ⟨e,he⟩ := iso i p
  refine ⟨e,fun z q g h => ?_,?_⟩
  · have hg : g = i (cls q) := Subtype.ext (h.trans (hi q).symm)
    rw [hg,he]
  intro t ht T hT z
  have ht' : transport ρ t 0 = (1 : ℤ) + 0 := (zero_add _).trans (ht.trans (add_zero _).symm)
  have hl := R.monodromy t 0
  rw [ht'] at hl
  obtain ⟨u,hu⟩ := hl
  have hp : u.map R.cover.continuous = t := Path.ext (funext hu)
  apply LinearMap.ext
  intro v
  obtain ⟨q,rfl⟩ := spanLoops i v
  let r := q.map (R.acts 1)
  let w : Path o o := (u.trans r).trans u.symm
  have hw : i (cls w) = rotate ρ (cls t) (i (cls q)) := by
    apply Subtype.ext
    rw [hi]
    change cls (((u.trans r).trans u.symm).map R.cover.continuous) =
      cls t + (i (cls q)).val - cls t
    erw [Path.map_trans,Path.map_trans,← Path.map_symm,hp,hi]
    rfl
  change e _ _ = e (Submodule.Quotient.mk z) (T (abelian _ p (i (cls q))))
  rw [← hT,← hw,he,he]
  change z.val r.toContinuousMap = z.val ((u.trans r).trans u.symm).toContinuousMap
  erw [addPath,addPath,inverse,add_comm (z.val u.toContinuousMap),add_neg_cancel_right]

theorem finite : Finite_Stmt := by
  intro Y _ a _ ρ Z R t m p hp
  obtain ⟨e,_⟩ := compare R p
  have : Finite (ρ.ker →+ ZMod p) := RudolphApply.finite ρ t m
  let f := fun g : Module.Dual (ZMod p) (values ρ.ker p) =>
    g.toAddMonoidHom.comp (abelian _ p)
  have : Finite (Module.Dual (ZMod p) (values ρ.ker p)) := Finite.of_injective f (by
    intro g h eq
    apply LinearMap.ext
    intro v
    obtain ⟨a,rfl⟩ := (universal ρ.ker p).1 v
    exact DFunLike.congr_fun eq a)
  have := Finite.of_injective e e.injective
  exact ⟨this,Module.Finite.of_finite⟩

end
end Frontier.RudolphPeriods
