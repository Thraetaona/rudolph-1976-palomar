module

public import Frontier.RudolphBook4Signs.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Topology
open scoped unitInterval
open Frontier.RudolphSmooth Frontier.RudolphTube Frontier.RudolphDiskExterior
  Frontier.RudolphZeroSurgery Frontier.RudolphCapPage Frontier.RudolphBookSum
  Frontier.RudolphMeridianLog Frontier.RudolphSingular Frontier.RudolphCircle
  Frontier.RudolphBookActual Frontier.RudolphBookGlue Frontier.RudolphBookSatellite
  FreeAddCommGroup
open Frontier.RudolphPatternFlow Frontier.RudolphBook4Frame Frontier.RudolphBook4Graph
  Frontier.RudolphBook4Join Frontier.RudolphPatternChart Frontier.RudolphBookBasis
  Frontier.RudolphBookNest Frontier.RudolphSmoothBranch Frontier.RudolphNestedLink
  Frontier.RudolphSignedBook Frontier.RudolphSmoothBraids Frontier.RudolphSmoothProfile
  Frontier.RudolphBookTrace Frontier.RudolphBookScale Frontier.RudolphBook4Axes
open Filter Complex
open scoped ContDiff ComplexConjugate
open Frontier.RudolphBook4Model
namespace Frontier.RudolphBook4Signs

theorem carry {F G} (frame : RudolphAmbientMove.Frame F G) (s : Bool)
    {T : Chart} (h : SmoothChart T) :
    SmoothChart ((fun x => F (1,reflect s x)) ∘ T ∘ flip s) := by
  let A : E → E := fun x => if s then x else (conj x.1,x.2)
  let B := reflect s
  have a : ContDiff ℝ ∞ A := by
    cases s
    · exact (conjCLE.contDiff.comp contDiff_fst).prodMk contDiff_snd
    · exact contDiff_id
  have b : ContDiff ℝ ∞ B := by
    cases s
    · exact contDiff_fst.prodMk (conjCLE.contDiff.comp contDiff_snd)
    · exact contDiff_id
  have ax : A ∘ A = id := by ext x <;> cases s <;> simp [A]
  have bx : B ∘ B = id := by ext x <;> cases s <;> simp [B,reflect]
  have ea (x) : A (put x) = put (flip s x) := by
    cases s
    · exact Prod.ext (Circle.coe_inv_eq_conj _).symm rfl
    · rfl
  have ap (p : E) : (A p).1 ∈ circle1 ↔ p.1 ∈ circle1 := by
    cases s <;> simp [A,circle1]
  have bp (p : E) : B p ∈ sphere3 ↔ p ∈ sphere3 := by
    cases s <;> simp [B,reflect,sphere3,radiusSq]
  obtain ⟨e,sub,_,fe,_,info,_⟩ := RudolphAmbientTransport.germ frame 1
  obtain ⟨g,hg⟩ := h
  refine ⟨e ∘ B ∘ g ∘ A,?_⟩
  intro x hx
  obtain ⟨eq,inj,good⟩ := hg (flip s x) hx
  let y := put x
  rw [← ea] at eq inj good
  have mem : B (g (A y)) ∈ e.source := sub (le_of_eq
    ((bp _).mpr (good.self_of_nhds.2.mpr ((ap _).mpr (Circle.norm_coe _)))))
  have sg := good.self_of_nhds.1
  have d := info _ mem
  have z : (e ∘ B ∘ g ∘ A) y = F (1,reflect s (T (flip s x))) := by
    simp only [Function.comp_apply,y,eq,fe]
    rfl
  refine ⟨z,?_,?_⟩
  · rw [fderiv_comp (put x) (f := B ∘ g ∘ A) (d.2.1.differentiableAt (by simp))
          ((b.contDiffAt.comp _ (sg.comp _ a.contDiffAt)).differentiableAt (by simp)),
        fderiv_comp (put x) (f := g ∘ A) (b.differentiable (by simp) _)
          ((sg.comp _ a.contDiffAt).differentiableAt (by simp)),
        fderiv_comp (put x) (f := A) (sg.differentiableAt (by simp)) (a.differentiable (by simp) _)]
    exact d.2.2.comp ((left b.contDiffAt (b := B) b.contDiffAt (by rw [bx])).comp
      (inj.comp (left a.contDiffAt (b := A) a.contDiffAt (by rw [ax]))))
  have q : ContinuousAt (B ∘ g ∘ A) y :=
    b.continuous.continuousAt.comp (sg.continuousAt.comp a.continuous.continuousAt)
  filter_upwards [a.continuous.continuousAt.eventually good,
    q.eventually (e.open_source.eventually_mem mem)] with p gp mp
  have e₁ := info _ mp
  refine ⟨e₁.2.1.comp _ (b.contDiffAt.comp _ (gp.1.comp _ a.contDiffAt)),?_⟩
  change radiusSq (e ((B ∘ g ∘ A) p)) = 1 ↔ _
  rw [e₁.1]
  exact (bp _).trans (gp.2.trans (ap p))

theorem signs : Signs_Stmt := by
  intro k R
  filter_upwards [link k R,model_smooth _ _ _ R.tower,tower _ _ _ R.tower] with ρ h sm tr
  refine ⟨h,?_⟩
  intro s
  let L := binding R.m R.a R.ts ρ
  let T := model R.a ρ R.ts
  have knot : Knot (sign s L) := by
    cases s
    · exact h.2.2.2.1
    · exact h.2.1
  have iso : Isotopic (sign s L) (sign s k) := by
    apply Relation.EqvGen.symm
    cases s
    · exact h.2.2.2.2.1
    · exact h.2.2.1
  obtain ⟨F,G,mv,car,pr⟩ := RudolphAmbientTransport.disks _ _ knot iso
  obtain ⟨g,hg,_⟩ := pr.2.1
  obtain ⟨v,hv⟩ := RudolphSignedBook.reverse s
  let f := fun x => F (1,reflect s x)
  obtain ⟨u,r,k'⟩ := RudolphSignedBook.move T (1/4) h.2.2.2.2.2.2 s f ⟨v.trans g,fun x => by
    change (g (v x)).val = f x.val
    rw [hg,hv]
    rfl⟩
  refine ⟨_,⟨u,?_⟩,carry mv.1 s sm,⟨r,k'⟩,?_⟩
  · intro z
    have e : reflect s (T (flip s (z,0))) = sign s L z := by
      have center : ∀ x : Circle, T (x,0) = L x := h.2.2.2.2.2.1
      cases s
      · change reflect false (T (z⁻¹,0)) = inverse L z
        rw [center,Circle.coe_inv_eq_conj]
        rfl
      · exact center z
    exact (congrArg (fun x => F (1,x)) e).trans (car _ (Circle.norm_coe _))
  obtain ⟨A,ma,ta⟩ := tr 0
  obtain ⟨B,mb,p⟩ := k'.2 _ _ ma
  rw [show oriented s 0 = 0 by cases s <;> simp [oriented]] at mb
  exact ⟨B,mb,transfer ta (RudolphBookScale.preserve p)⟩

theorem sources : Sources_Stmt := by
  intro n m K idx pos G
  filter_upwards [eventually_all.mpr (fun i => signs (K i) (G.rep i))] with ρ h
  have piece (j : Fin m) : ∃ U, Realizes (occurrence K idx pos j) U ∧ SmoothChart U ∧
      let R := G.rep (idx j)
      (∃ g, Transports (model R.a ρ R.ts) U (1/4) (pos j) g) ∧
        ∃ B, Marked U (1/4) 0 B ∧ Traces B R.ts 0 := (h (idx j)).2 (pos j)
  choose W hw using piece
  choose A ha using fun j => (hw j).2.2.2
  exact ⟨W,A,⟨⟨fun i => (h i).1,fun j => ⟨(hw j).1,(hw j).2.2.1⟩⟩,ha⟩,
    fun j => ⟨(hw j).2.1,independent (hw j).1 (hw j).2.1⟩⟩

end Frontier.RudolphBook4Signs
end
