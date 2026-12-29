module

public import Frontier.RudolphOrbitSpan.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Frontier.RudolphOrbitSpan
open Frontier.RudolphSingular Frontier.RudolphSpace
open LaurentPolynomial
noncomputable section

theorem seeds : Seeds_Stmt := by
  intro R V _ _ _ _ D one mul Z keep s fs
  let A := LaurentPolynomial R
  let eval : A →ₐ[R] Module.End R V :=
    AddMonoidAlgebra.lift R (Module.End R V) ℤ {
      toFun := fun n => D n.toAdd
      map_one' := LinearMap.ext one
      map_mul' := fun n m => LinearMap.ext fun x => (mul n.toAdd m.toAdd x).symm }
  let _ : Module A V := Module.compHom V eval.toRingHom
  let _ : IsNoetherianRing A :=
    IsLocalization.isNoetherianRing (Submonoid.powers (Polynomial.X : Polynomial R)) _ inferInstance
  have step (n : ℤ) (r : R) (v : V) : (C r * T n) • v = r • D n v := by
    change eval (C r * T n) v = _
    rw [← single_eq_C_mul_T]
    unfold eval
    rw [AddMonoidAlgebra.lift_single]
    rfl
  have mono (v : V) (n : ℤ) : T (R := R) n • v = D n v := by
    simpa using step n 1 v
  have stay (P : Submodule R V) (st : ∀ n v, v ∈ P → D n v ∈ P)
      (a : A) (v : V) (h : v ∈ P) : a • v ∈ P := by
    induction a using LaurentPolynomial.induction_on' with
    | add a b ha hb => rw [add_smul]; exact P.add_mem ha hb
    | C_mul_T n r => rw [step]; exact P.smul_mem _ (st n v h)
  let Z' : Submodule A V :=
    { carrier := Z
      add_mem' := Z.add_mem
      zero_mem' := Z.zero_mem
      smul_mem' := fun a v hv => stay Z keep a v hv }
  have spans (t : Set V) (v : V) :
      v ∈ Submodule.span A t ↔ v ∈ Submodule.span R (orbit D t) := by
    let P := Submodule.span R (orbit D t)
    have st (n : ℤ) (x : V) (hx : x ∈ P) : D n x ∈ P := by
      induction hx using Submodule.span_induction with
      | mem y h =>
        obtain ⟨z,hz,m,rfl⟩ := h
        exact Submodule.subset_span ⟨z,hz,n+m,mul _ _ _⟩
      | zero => rw [map_zero]; exact P.zero_mem
      | add _ _ _ _ x y => rw [map_add]; exact P.add_mem x y
      | smul r _ _ x => rw [map_smul]; exact P.smul_mem r x
    constructor
    · intro hv
      induction hv using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span ⟨x,hx,0,(one x).symm⟩
      | zero => exact P.zero_mem
      | add _ _ _ _ x y => exact P.add_mem x y
      | smul r _ _ x => exact stay P st r _ x
    · intro hv
      let Q := Submodule.span A t
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨z,hz,m,rfl⟩ := hx
        rw [← mono]
        exact Q.smul_mem _ (Submodule.subset_span hz)
      | zero => exact Q.zero_mem
      | add _ _ _ _ x y => exact Q.add_mem x y
      | smul r x _ h =>
        rw [← one x,← step]
        exact Q.smul_mem _ h
  have fg : (Z' ⊓ Submodule.span A s).FG := (Submodule.fg_span fs).of_le inf_le_right
  obtain ⟨t,ft,ht⟩ := Submodule.fg_def.mp fg
  refine ⟨t,ft,fun v hv => ?_,fun v hv h => (spans t v).mp ?_⟩
  · have h : v ∈ Submodule.span A t := Submodule.subset_span hv
    rw [ht] at h
    exact h.1
  · rw [ht]; exact ⟨hv,(spans s v).mpr h⟩

theorem lifts : Lifts_Stmt := by
  classical
  intro X G _ _ _ x π W h l _ a one s fs
  let p : C(W.TotalSpace,X) := ⟨W.proj,W.continuous_proj⟩
  let q (u : Tri W.TotalSpace) := p.comp u
  let move (g : G) : C(W.TotalSpace,W.TotalSpace) := ⟨deck W g,h.acts _⟩
  let S := {u : Tri W.TotalSpace | q u ∈ s}
  have fin : (q '' S).Finite := fs.subset (by rintro _ ⟨u,hu,rfl⟩; exact hu)
  let f (b : q '' S) := b.property.choose
  have hf (b : q '' S) : q (f b) = b.val := b.property.choose_spec.2
  let _ : Finite (q '' S) := fin
  let r : ((q '' S) × l.ker) → Tri W.TotalSpace :=
    fun b => (move b.2.val).comp (f b.1)
  refine ⟨Set.range r,Set.finite_range _,fun u hu => ?_⟩
  let b : q '' S := ⟨q u,u,hu,rfl⟩
  let v := f b
  have eq : p.comp v = p.comp u := hf b
  let K := RudolphSmall.blow
  obtain ⟨g,hg,_⟩ := h.principal (v RudolphSmall.v₀) (u RudolphSmall.v₀)
    (DFunLike.congr_fun eq _)
  have he (y : Δ2) : deck W g (v y) = u y := by
    have e : (fun t : unitInterval => move g (v (K (t,y)))) =
        fun t => u (K (t,y)) := h.cover.eq_of_comp_eq (by fun_prop) (by fun_prop)
          (funext fun t => DFunLike.congr_fun eq (K (t,y))) 0 (by rw [K.apply_zero]; exact hg)
    have h' := congr_fun e 1
    rw [K.apply_one] at h'
    exact h'
  let n := l g
  let c : l.ker := ⟨-(n • a) + g, by
    rw [AddMonoidHom.mem_ker,map_add,map_neg,map_zsmul,one,zsmul_eq_mul,mul_one,Int.cast_id]; exact neg_add_cancel n⟩
  refine ⟨r (b,c),⟨_,rfl⟩,n,ContinuousMap.ext fun y => ?_⟩
  rw [← he]
  change deck W g (v y) = deck W (n • a) (deck W (-(n • a) + g) (v y))
  apply congrArg (fun z : G => (⟨(v y).proj,z⟩ : W.TotalSpace))
  suffices ∀ w : G, g + w = n • a + (-(n • a) + g + w) from this (v y).snd
  intro w
  rw [add_assoc,add_neg_cancel_left]

end
end Frontier.RudolphOrbitSpan
