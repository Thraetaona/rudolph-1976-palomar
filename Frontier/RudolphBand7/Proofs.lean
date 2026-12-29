module

public import Frontier.RudolphBand7.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2500000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphSmall Frontier.RudolphModel5 Frontier.RudolphCaps5Glue
  FreeAddCommGroup Set Topology
open scoped unitInterval
open Canon Frontier.RudolphPageCups Frontier.RudolphFlux Frontier.RudolphDual4Cap
  Frontier.RudolphStokes Frontier.RudolphDual4Coordinates Frontier.RudolphOriented
  Frontier.RudolphPrism5 Frontier.RudolphLocal5 Frontier.RudolphCross5 Frontier.RudolphLocal6
  Frontier.RudolphCohom6Radial Frontier.RudolphCohom6Restrict Frontier.RudolphCohom6Collar
  Frontier.RudolphCohom6Chain Frontier.RudolphCohom6Cup
  Frontier.RudolphBookAnnuli Frontier.RudolphBookCyclic Frontier.RudolphCaps5Open
variable {X Y S B D : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S]
namespace Frontier.RudolphBand7

theorem lift : Lift_Stmt := by
  intro X Y B D _ _ _ _ _ _ _ A e inj eq i cov γ joint all
  subst A
  let g : C(D × Circle,Y) :=
    ⟨fun x => (γ x.1 x.2).val,continuous_prod_of_discrete_left.mpr fun b =>
      continuous_subtype_val.comp (γ b).continuous⟩
  obtain ⟨a,ha⟩ := descend (i.comp g) e (e.continuous.isClosedEmbedding inj).isEmbedding
    (fun x => (all (γ x.1 x.2)).mpr ⟨_,_,rfl⟩)
  have ag (x) : e (a x) = i (g x) := DFunLike.congr_fun ha x
  have side (u) : (a u).2 = RudolphBookCyclic.inner ∨ (a u).2 = outerRim := by
    by_contra! n
    exact (γ u.1 u.2).property ⟨_,_,n.1,n.2,ag u⟩
  have ne : RudolphBookCyclic.inner ≠ outerRim := by
    intro h
    have q : (1:ℝ)/4 = 1/2 := congrArg Subtype.val h
    norm_num at q
  let j : I × (D × Circle) → B × Radial :=
    fun x => ((a x.2).1,bandRadius (a x.2).2 x.1)
  have cj : Continuous j := by
    apply Continuous.prodMk (a.continuous.fst.comp continuous_snd)
    apply Continuous.subtype_mk
    let s := {x : I × (D × Circle) | (a x.2).2 = RudolphBookCyclic.inner}
    have cl : IsClosed s := isClosed_eq (by fun_prop) continuous_const
    have op : IsOpen s := by
      have eq : s = {x | (a x.2).2 ≠ outerRim} := Set.ext fun x =>
        ⟨fun h h₀ => ne ((show (a x.2).2 = RudolphBookCyclic.inner from h).symm.trans h₀),
         fun h => (side x.2).resolve_right h⟩
      rw [eq]
      exact isOpen_ne_fun (by fun_prop) continuous_const
    exact Continuous.if (by intro x hx; exact ((show IsClopen s from ⟨cl,op⟩).frontier_eq.subset hx).elim) (by fun_prop) (by fun_prop)
  have hj (t : I) (u) : ((j (t,u)).2 : ℝ) =
      if (a u).2 = RudolphBookCyclic.inner then 1/4 + (t:ℝ)/16 else 1/2 - (t:ℝ)/16 := rfl
  have start (u) : j (0,u) = a u := by
    refine Prod.ext rfl ?_
    apply Subtype.ext
    rw [hj]
    rcases side u with h|h
    · rw [ite_eq_left h,h]; change (1:ℝ)/4 + 0/16 = 1/4; ring
    rw [ite_eq_right (fun h' => ne (h'.symm.trans h)),h]
    change (1:ℝ)/2 - 0/16 = 1/2
    ring
  let F : C(I × (D × Circle),X) := ⟨e ∘ j,e.continuous.comp cj⟩
  have init (u) : F (0,u) = i (g u) := by
    change e (j (0,u)) = _
    rw [start,ag]
  let R := cov.liftHomotopy F g init
  let b : C((D × Circle) × I,Y) := ⟨R ∘ Prod.swap,R.continuous.comp continuous_swap⟩
  have proj (u t) : i (b (u,t)) = e (j (t,u)) :=
    congrFun (cov.liftHomotopy_lifts F g init) (t,u)
  have first (u) : b (u,0) = g u := cov.liftHomotopy_zero F g init u

  have unique {u v : D × Circle} {t l : I} (h : j (t,u) = j (l,v)) :
      a u = a v ∧ t = l := by
    have h₁ : (a u).1 = (a v).1 := show (j (t,u)).1 = (j (l,v)).1 from congrArg Prod.fst h
    have hh := congrArg (fun p : B × Radial => (p.2 : ℝ)) h
    change ((j (t,u)).2:ℝ) = ((j (l,v)).2:ℝ) at hh
    rw [hj,hj] at hh
    split at hh <;> split at hh
    · next i₁ i₂ => exact ⟨Prod.ext h₁ (i₁.trans i₂.symm),Subtype.ext (by linarith)⟩
    · linarith [t.2.2,l.2.2]
    · linarith [t.2.2,l.2.2]
    next i₁ i₂ => exact ⟨Prod.ext h₁ ((side u).resolve_left i₁ |>.trans ((side v).resolve_left i₂).symm),
      Subtype.ext (by linarith)⟩
  refine ⟨⟨b,fun _ _ => first _,?_,?_,?_⟩⟩
  · intro u t
    constructor
    · intro h
      have hr : (j (t,u)).2 = RudolphBookCyclic.inner ∨ (j (t,u)).2 = outerRim := by
        by_contra! n
        exact h ⟨_,_,n.1,n.2,(proj u t).symm⟩
      have e := hj t u
      apply Subtype.ext
      change (t:ℝ) = 0
      rcases hr with h|h <;> rw [h] at e <;> split at e <;>
        first | (change (1:ℝ)/4 = _ at e; linarith [t.2.2]) | (change (1:ℝ)/2 = _ at e; linarith [t.2.2])
    rintro rfl
    rw [first]
    exact (γ u.1 u.2).property
  · rintro ⟨u,t⟩ ⟨v,l⟩ h
    obtain ⟨ha,rfl⟩ := unique (inj (((proj u t).symm.trans (congrArg i h)).trans (proj v l)))
    have same : (fun s => b (u,s)) = (fun s => b (v,s)) := by
      refine cov.eq_of_comp_eq (show Continuous (fun s => b (u,s)) by fun_prop) (show Continuous (fun s => b (v,s)) by fun_prop) ?_ t h
      funext s
      exact (proj u s).trans ((congrArg e (show j (s,u) = j (s,v) from by
        simp only [j,ha])).trans (proj v s).symm)
    have uv : g u = g v := (first u).symm.trans ((congrFun same 0).trans (first v))
    exact Prod.ext (joint (Subtype.ext uv)) rfl
  let T := Icc (5/16:ℝ) (7/16)
  let M := range (e ∘ (fun x : B × ↥T =>
    (x.1,⟨x.2.val,by constructor <;> linarith [x.2.2.1,x.2.2.2]⟩)))
  have closedM : IsClosed M := (isCompact_range (e.continuous.comp (show Continuous
    (fun x : B × ↥T => (x.1,(⟨x.2.val,by constructor <;> linarith [x.2.2.1,x.2.2.2]⟩:Radial))) by
      fun_prop))).isClosed
  suffices eq : i ⁻¹' remainder e ∪ b '' {x | x.2 ≠ 1} = i ⁻¹' Mᶜ by
    rw [eq]
    exact closedM.isOpen_compl.preimage i.continuous
  ext y
  constructor
  · rintro (hy|⟨⟨u,t⟩,ht,rfl⟩) ⟨⟨a₀,r⟩,he⟩
    · exact hy ⟨a₀,⟨r.val,by constructor <;> linarith [r.2.1,r.2.2]⟩,
        fun h => by have : r.val = (1:ℝ)/4 := congrArg Subtype.val h; linarith [r.2.1],
        fun h => by have : r.val = (1:ℝ)/2 := congrArg Subtype.val h; linarith [r.2.2],he⟩
    have ht' : (t:ℝ) < 1 := lt_of_le_of_ne t.2.2 (fun h => ht (Subtype.ext h))
    have h : r.val = ((j (t,u)).2:ℝ) := congrArg (fun p : B × Radial => (p.2:ℝ))
      (inj (he.trans (proj u t)))
    rw [hj] at h
    split at h <;> linarith [r.2.1,r.2.2]
  intro hy
  by_cases h : y ∈ i ⁻¹' remainder e
  · exact Or.inl h
  right
  change ¬ ¬ ∃ z r, r ≠ RudolphBookCyclic.inner ∧ r ≠ outerRim ∧ e (z,r) = i y at h
  obtain ⟨z,r,_,_,er⟩ := not_not.mp h
  have outside : (r:ℝ) < 5/16 ∨ 7/16 < (r:ℝ) := by
    by_contra! n
    exact hy ⟨(z,⟨r.val,n⟩),er⟩

  have reach : ∃ d : Radial, (d = RudolphBookCyclic.inner ∨ d = outerRim) ∧
      ∃ t : I, t ≠ 1 ∧ bandRadius d t = r := by
    rcases outside with h|h
    · refine ⟨RudolphBookCyclic.inner,Or.inl rfl,⟨16*(r.val-1/4),by constructor <;>
        linarith [r.2.1]⟩,fun e => ?_,?_⟩
      · have : 16*(r.val-1/4) = 1 := congrArg Subtype.val e
        linarith
      apply Subtype.ext
      simp only [bandRadius,ite_true]
      ring
    refine ⟨outerRim,Or.inr rfl,⟨16*(1/2-r.val),by constructor <;>
      linarith [r.2.2]⟩,fun e => ?_,?_⟩
    · have : 16*(1/2-r.val) = 1 := congrArg Subtype.val e
      linarith
    apply Subtype.ext
    simp only [bandRadius,ite_eq_right ne.symm]
    ring
  obtain ⟨d,hd,t,nt,et⟩ := reach
  let P : C(I,X) := ⟨fun s => e (z,bandRadius d ((σ s)*t)),by
    apply e.continuous.comp
    apply continuous_const.prodMk
    apply Continuous.subtype_mk
    by_cases hd : d = RudolphBookCyclic.inner <;> simp [hd] <;> fun_prop⟩
  have hs : P 0 = i y := by
    change e (z,bandRadius d ((σ 0)*t)) = _
    rw [unitInterval.symm_zero,one_mul,et,er]
  have he : P 1 = e (z,d) := by
    change e (z,bandRadius d ((σ 1)*t)) = _
    rw [unitInterval.symm_one,zero_mul]
    have hz : bandRadius d 0 = d := by
      apply Subtype.ext
      rcases hd with rfl|rfl
      · simp only [bandRadius,ite_true]; change (1:ℝ)/4 + 0/16 = 1/4; ring
      simp only [bandRadius,ite_eq_right ne.symm]; change (1:ℝ)/2 - 0/16 = 1/2; ring
    rw [hz]
  let q := cov.liftPath P y hs
  have above (s) : i (q s) = P s := congrFun (cov.liftPath_lifts _ _ hs) s
  have last := (above 1).trans he
  have a1 : i (q 1) ∈ remainder e := by
    rintro ⟨w,l,h₁,h₂,k⟩
    have el : l = d := congrArg Prod.snd (inj (k.trans last))
    exact hd.elim (fun h => h₁ (el.trans h)) (fun h => h₂ (el.trans h))
  obtain ⟨u,v,h⟩ := (all ⟨q 1,a1⟩).mp ⟨(z,d),last.symm⟩
  have eg : q 1 = g (u,v) := congrArg Subtype.val h
  have hcoord : a (u,v) = (z,d) := inj ((ag _).trans ((congrArg i eg.symm).trans last))
  have same : (fun s => b ((u,v),(σ s)*t)) = q := by
    refine cov.eq_of_comp_eq (by fun_prop) q.continuous ?_ 1 ?_
    · funext s
      exact (proj _ _).trans (by simp only [j,hcoord];exact (above s).symm)
    rw [unitInterval.symm_one,zero_mul,first,eg]
  refine ⟨((u,v),t),nt,?_⟩
  have h0 := congrFun same 0
  rw [unitInterval.symm_zero,one_mul] at h0
  exact h0.trans (cov.liftPath_zero _ _ hs)

end Frontier.RudolphBand7
end
