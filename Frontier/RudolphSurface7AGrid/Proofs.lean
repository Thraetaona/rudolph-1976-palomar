module

public import Frontier.RudolphSurface7AGrid.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphZHolonomy
open scoped Classical unitInterval
namespace Frontier.RudolphSurface7AGrid
open Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphPhase
  Frontier.RudolphBookAnnuli Frontier.RudolphBookCyclic Frontier.RudolphBookLoops
  Frontier.RudolphTowers Frontier.RudolphBookGlue Frontier.RudolphMonodromy
  Frontier.RudolphHandles5Socket Frontier.RudolphHandle4Bridge Frontier.RudolphHandle4Rim
  Frontier.RudolphHandle4Radial Frontier.RudolphCircle
open Set Complex Frontier.RudolphSurface6HChart
open Frontier.RudolphSurface6IArc Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphCaps5Select Frontier.RudolphSurface6KPath Frontier.RudolphSurface6LGraph
variable {X : Type} [TopologicalSpace X] {n m N : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {A : Set X} {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {G : Diagram K idx pos} {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}
    {J : Slice Z A h ≃ₜ ↥(page D.phase)} {B : Forest N} {i : Fin N}
    {Y : Type} [TopologicalSpace Y] {p q : ℕ}


theorem shiftCis (hp : 0 < p) (x : ℝ) (j : ℕ) :
    cis ((x+j)/p) = cis ((x+(j%p:ℕ))/p) := by
  have h : (↑(j%p:ℕ):ℝ) + (p:ℝ) * ((j/p:ℕ):ℝ) = j := by
    exact_mod_cast Nat.mod_add_div j p
  have e : (x+j)/p = (x+(j%p:ℕ))/p + ((j/p:ℕ):ℝ) := by field_simp; linarith
  rw [e,cis_add,cis_nat,mul_one]

theorem indexing : Point_Stmt := by
  intro p q hp hq v j t
  simp only [RudolphSurface6IArc.segment,point]
  rw [show v+j+1/2+(t:ℝ) = v+1/2+t+j by ring,shiftCis hq,
      show v+1/2+t+(j%q:ℕ) = v+(j%q:ℕ)+1/2+(t:ℝ) by ring,
      show v+j+1 = v+1+j by ring,shiftCis hp,
      show v+1+(j%p:ℕ) = v+(j%p:ℕ)+1 by ring]

def base (q : ℕ) (b : ℕ) := (1/2 - b - 1 : ℝ)/q

theorem atRow (hq : 0 < q) (v : ℝ) (b c : ℕ) (t : I) :
    spin p q (v + b + 1) (rootSection p q (cis (base q b + ((c:ℝ)+t)/q))) =
      point p q v b c t := by
  have eq : (cis (base q b + ((c:ℝ)+t)/q):ℂ)^q = -(cis t:ℂ) := by
    rw [base,← add_div,← Circle.coe_pow,turn_div _ hq,
      show 1/2 - b - 1 + ((c:ℝ)+t) = (1/2+(t:ℝ)+c)-((b:ℝ)+1) by ring,cis_sub,cis_add,cis_nat,
      cis_add b,cis_nat,show cis 1 = 1 by simpa using cis_nat 1,
      one_mul,div_one,mul_one,cis_add,Circle.coe_mul,half,neg_one_mul]
  simp only [spin,rootSection,point,eq,← cis_add,sub_eq_add_neg]
  rw [show (v + b + 1)/(q:ℝ) + (base q b + ((c:ℝ)+t)/q) =
    (v+c+1/2+t)/q by unfold base;ring]

def InChart (J : Slice Z A h ≃ₜ ↥(page D.phase)) (C : Cut B i R)
    (z : Slice Z A h) (s : Point) :=
  ∃ w, w.val = s ∧ (J z).val = C.family.place w

theorem unique {C : Cut B i R} {z z' : Slice Z A h} {s : Point}
    (a : InChart J C z s) (b : InChart J C z' s) : z = z' := by
  obtain ⟨w,hw,ew⟩ := a
  obtain ⟨u,hu,eu⟩ := b
  have : w = u := Subtype.ext (hw.trans hu.symm)
  exact J.injective (Subtype.ext (ew.trans (this ▸ eu.symm)))

theorem coordinates (hp : 0 < p) (v : ℝ) (b c : ℕ) :
    point p q v b c 0 = verts q v c ∧ point p q v b c 1 = verts q v (c+1) := by
  simp [point,verts,cis_zero,show cis 1 = 1 by simpa using cis_nat 1,
    zero_cpow (inv_ne_zero (by exact_mod_cast hp.ne' : (p:ℂ) ≠ 0))]
  congr 2
  ring

theorem grid : Grid_Stmt := by
  intro X _ n m K idx pos A D Z h x G R J V st hj i k f cir y a
  obtain ⟨v,hv,stepLaw⟩ := cir
  let p := G.D.p i
  let q := G.D.q i
  let C := V i
  have num := G.label.numeric G.D.block
  have hp : 0 < p := lt_of_lt_of_le (by decide : 0 < 2) (num.size i).1
  have hq : 0 < q := hp.trans (num.size i).2
  obtain ⟨_,placed⟩ := st.1
  obtain ⟨⟨P,pat,inj,u,phase,_,fills⟩,_,_,_⟩ := placed i
  have vv : cis v ^ G.D.copies i = u⁻¹ := by
    obtain ⟨w,hw,ew⟩ := stepLaw 0 0
    have pg := (J (step f 0 0)).property
    change D.phase (J _).val = 1 at pg
    rw [ew,phase,pat.phase,hw,← RudolphSurface6IArc.arc hp hq,
      (power hp q _ _ (Circle.norm_coe _).le).2.1,
      show direction (cis v:ℂ) = cis v from Circle.ext (by
        rw [direction_val (Circle.coe_ne_zero _),Circle.norm_coe,ofReal_one,div_one])] at pg
    exact eq_inv_of_mul_eq_one_right pg
  have vv' (b : ℕ) : cis (v + b + 1) ^ G.D.copies i = u⁻¹ := by
    rw [cis_add,cis_add,cis_nat,show cis 1 = 1 by simpa using cis_nat 1,mul_one,mul_one,vv]
  choose H left right hi using fun b =>
    RudolphHandle4Rim.move (num.size i).1 hq pat J hj C.family.place inj u phase _ (vv' b)
  let F (b : ℕ) : C(ℝ,Slice Z A h) :=
    ⟨fun t => H b (0,cis (base q b + t/q)),by fun_prop⟩
  let E (b c : ℕ) := step (F b) c
  have here (b c : ℕ) (t : I) : InChart J C (E b c t) (point p q v b c t) := by
    obtain ⟨w,hw,ew⟩ := left b (cis (base q b + ((c:ℝ)+t)/q))
    refine ⟨w,hw.trans (atRow hq v b c t),Subtype.ext ?_⟩
    rw [hj]
    have eq : E b c t = H b (0,cis (base q b + ((c:ℝ)+t)/q)) := by
      simp [E,step,chord,F]
    rw [eq]
    exact ew
  refine ⟨v,E,hv,⟨?_,?_,?_⟩,?_⟩
  · intro j
    apply ContinuousMap.ext
    intro t
    have z := stepLaw j t
    rw [indexing hp hq] at z
    exact unique z (here _ _ _)
  · intro b c t
    obtain ⟨w,_,e⟩ := here b c t
    exact ⟨w,e.symm⟩
  · have start (b c : ℕ) : InChart J C (E b c 0) (verts q v c) :=
      (coordinates hp v b c).1 ▸ here b c 0
    have en (b c : ℕ) : InChart J C (E b c 1) (verts q v (c+1)) :=
      (coordinates hp v b c).2 ▸ here b c 1
    refine ⟨fun c => E 0 c 0,?_,fun b c => ⟨unique (start b c) (start _ _),unique (en b c) (start _ _)⟩⟩
    have e : verts q v q = verts q v 0 := by
      unfold verts
      rw [show v+q+1/2 = v+1/2+q by ring, shiftCis hq,Nat.mod_self]
      simp
    exact unique (e ▸ start 0 q : InChart J C _ (verts q v 0)) (start _ _)
  intro b
  let r : C(Circle,Slice Z A h) := ⟨fun z => H b (1,z),by fun_prop⟩
  let M : C(Circle × I,Slice Z A h) := ⟨fun z => H b (σ z.2,z.1),by fun_prop⟩
  obtain ⟨d,ed⟩ := rotate a r M (fun _ => by simp [M,r]) true (base q b) hq (F b) (fun _ => by simp [F,M,longitude])
  have rim : Rim J C v b r := by
    intro z
    obtain ⟨w,hw,ew⟩ := right b z
    exact ⟨w,hw,Subtype.ext ((hj _).trans ew)⟩
  refine ⟨r,d,rim,?_,hi b,ed⟩
  have hf := fills (v + b + 1)
  rw [vv',mul_inv_cancel] at hf
  obtain ⟨g,ng,fig⟩ := hf
  let l : C(↥(page D.phase),Slice Z A h) := ⟨J.symm,J.symm.continuous⟩
  have eq : r = l.comp g := by
    apply ContinuousMap.ext
    intro z
    obtain ⟨w,hw,ew⟩ := rim z
    obtain ⟨w',hw',ew'⟩ := fig z
    have we : w = w' := Subtype.ext (hw.trans hw'.symm)
    exact J.injective (show J (r z) = J (J.symm (g z)) by
      refine Eq.trans ?_ (J.apply_symm_apply (g z)).symm
      exact Subtype.ext (ew.trans ((congrArg C.family.place we).trans ew'.symm)))
  rw [eq]
  exact RudolphHandle4Bond.pushNull l ng

end Frontier.RudolphSurface7AGrid
end
