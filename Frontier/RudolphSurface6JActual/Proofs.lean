module

public import Frontier.RudolphSurface6JActual.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1400000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphZHolonomy
open scoped Classical unitInterval
namespace Frontier.RudolphSurface6JActual

open Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphPhase
  Frontier.RudolphBookAnnuli Frontier.RudolphBookCyclic Frontier.RudolphBookLoops
  Frontier.RudolphTowers Frontier.RudolphBookGlue Frontier.RudolphMonodromy
  Frontier.RudolphHandles5Socket Frontier.RudolphHandle4Bridge
open Set Complex Frontier.RudolphSurface6HChart
open Frontier.RudolphSurface6IArc Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphCaps5Select
variable {X : Type} [TopologicalSpace X] {n m N : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {A : Set X} {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {G : Diagram K idx pos} {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}
    {J : Slice Z A h ≃ₜ ↥(page D.phase)} {B : Forest N} {i : Fin N}



theorem along {C : Cut B i R} {F : Book ↥(shell (B.p i) (B.q i))}
    (hp : 0 < B.p i) (hq : 0 < B.q i) (pattern : Pattern (B.p i) (B.q i) C.b F)
    (site : Site F D (B.copies i) C.family.place)
    (fits : ∀ u, (J (C.circles u)).val = C.family.chart u) (r : Radial) (c : Fin (B.copies i)) :
    Route J C r c := by
  let p := B.p i
  let q := B.q i
  let s := B.positive (B.root i)
  obtain ⟨θ,hθ⟩ := Circle.exp_surjective (C.family.slots.label c)
  let v := θ/(2*Real.pi)
  have vv : cis v = C.family.slots.label c := by
    change Circle.exp (θ/(2*Real.pi)*(2*Real.pi)) = _
    rw [div_mul_cancel₀ _ (by positivity : 2*Real.pi ≠ 0)]
    exact hθ
  obtain ⟨co,ends,all⟩ := RudolphSurface6HChart.chart hp q s (cis v) r
  let f : C(Circle × I,↥(shell p q)) :=
    ⟨fun a => ⟨reach p q s (cis v) r a,(all a).1⟩,co.subtype_mk _⟩
  have start (z : Circle) : C.family.place (f (z,0)) = (J (seam C r c z)).val := by
    obtain ⟨w,hw,he⟩ := C.family.inside c z r
    have e : f (z,0) = w := by
      apply Subtype.ext
      exact (ends z).1.trans (by rw [vv]; exact hw.symm)
    rw [e,← he]
    exact (fits (c,z,r)).symm
  obtain ⟨_,u,phase,_,_⟩ := site
  have read (a) : D.phase (C.family.place (f a)) = u * cis v ^ B.copies i := by
    rw [phase,pattern.phase]
    exact congrArg (fun x : Circle => u * x ^ B.copies i) (all a).2
  have inPage (a) : C.family.place (f a) ∈ page D.phase := by
    change D.phase _ = 1
    rw [read,← read (1,0),start]
    exact (J (seam C r c 1)).property
  let H : C(Circle × I,Slice Z A h) :=
    ⟨fun a => J.symm ⟨C.family.place (f a),inPage a⟩,
      J.symm.continuous.comp ((C.family.place.continuous.comp f.continuous).subtype_mk _)⟩
  have calcH (a) : (J (H a)).val = C.family.place (f a) := by
    simp [H]
  refine ⟨v,H,vv,?_,fun a => ⟨f a,rfl,calcH a⟩,?_⟩
  · intro z
    exact J.injective (Subtype.ext ((calcH (z,0)).trans (start z)))
  intro j t
  let z := longitude s (slot p q v j t)
  refine ⟨f (z,1),?_,calcH _⟩
  have inv : longitude s z = slot p q v j t := by
    dsimp [z]
    cases s <;> simp [longitude]
  exact (ends z).2.trans (by rw [inv]; exact RudolphSurface6IArc.arc hp hq v j t)

theorem actual : Route_Stmt := by
  intro X _ n m K idx pos A D Z h x G R J V stable i r c
  have num := G.label.numeric G.D.block
  have hp := lt_of_lt_of_le (by decide : 0 < 2) (num.size i).1
  obtain ⟨_,placed⟩ := stable.1
  obtain ⟨⟨F,pat,site⟩,_,_,fits⟩ := placed i
  exact along hp (hp.trans (num.size i).2) pat site fits r c

theorem inside : Inside_Stmt := by
  rintro X _ A D Z h x R J N B i C r c hp ⟨v,H,_,start,all,_⟩
  let L : C(Circle,Slice Z A h) := ⟨fun z => H (z,1),by fun_prop⟩
  refine ⟨L,⟨{ toFun := fun a => H (a.2,a.1)
               continuous_toFun := by fun_prop
               map_zero_left := start
               map_one_left := fun _ => rfl }⟩,?_⟩
  intro z
  obtain ⟨w,hw,eq⟩ := all (z,1)
  refine ⟨⟨w,eq.symm⟩,w,?_,eq⟩
  rw [hw,(RudolphSurface6HChart.chart hp _ _ _ _).2.1 z |>.2,
    (power hp _ _ _ (Circle.norm_coe _).le).2.1,Circle.norm_coe]

end Frontier.RudolphSurface6JActual
end

