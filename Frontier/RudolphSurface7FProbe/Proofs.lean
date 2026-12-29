module

public import Frontier.RudolphSurface7FProbe.Statements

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
namespace Frontier.RudolphSurface7FProbe
open Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphPhase
  Frontier.RudolphBookAnnuli Frontier.RudolphBookCyclic Frontier.RudolphBookLoops
  Frontier.RudolphTowers Frontier.RudolphBookGlue Frontier.RudolphMonodromy
  Frontier.RudolphHandles5Socket Frontier.RudolphHandle4Bridge Frontier.RudolphHandle4Rim
  Frontier.RudolphHandle4Radial Frontier.RudolphCircle
open Set Complex Frontier.RudolphSurface6HChart
open Frontier.RudolphSurface6IArc Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphCaps5Select Frontier.RudolphSurface6KPath Frontier.RudolphSurface6LGraph
open Frontier.RudolphHandles5Branch Frontier.RudolphHandles5Probe
  Frontier.RudolphHandles5Layer Frontier.RudolphHandles5Rank Frontier.RudolphSurface7AGrid
  Frontier.RudolphSurface7BTree Frontier.RudolphSurface7CTour Frontier.RudolphSurface7DCollect
  Frontier.RudolphSurface7EInk
variable {X : Type} [TopologicalSpace X] {n m N : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {A : Set X} {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {G : Diagram K idx pos} {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}
    {J : Slice Z A h ≃ₜ ↥(page D.phase)} {B : Forest N} {i : Fin N}
    {Y : Type} [TopologicalSpace Y] {p q : ℕ}


theorem layerPoint : Read_Stmt := by
  intro p q hp hq b c t
  let w := RudolphSurface7AGrid.point p q 0 b c t
  have cis1 : cis 1 = 1 := by simpa using cis_nat 1
  have wp : w.2 ^ p = 1 - (cis t:ℂ) := by
    simp only [w,RudolphSurface7AGrid.point,mul_pow,cpow_nat_inv_pow _ hp.ne',← Circle.coe_pow,turn_div _ hp,
      zero_add,cis_add,cis_nat,cis1,one_mul,Circle.coe_one]
  have small : ‖w.2‖ ≤ 2 := by
    have k := norm_sub_le (1:ℂ) (cis t:ℂ)
    rw [← wp,norm_pow,norm_one,Circle.norm_coe] at k
    by_contra! bad
    linarith [le_self_pow₀ (show 1 ≤ ‖w.2‖ by linarith) hp.ne']
  refine ⟨?_,small,?_⟩
  · have first : (w.1:ℂ)^q = -(cis t:ℂ) := by
      simp only [w,RudolphSurface7AGrid.point,← Circle.coe_pow,turn_div _ hq,zero_add,cis_add,cis_nat,one_mul,
        Circle.coe_mul,half,neg_one_mul]
    change value p q w = _
    rw [value,wp,cutoff_one small,ofReal_one,one_mul,first];ring
  intro v
  simp only [spin,RudolphSurface7AGrid.point,zero_add,← cis_add,← Circle.coe_mul,← mul_assoc]
  rw [← add_div,← add_div]
  simp only [add_assoc]

theorem sheetAt (hp : 0 < p) (_hq : 0 < q) (cop : p.Coprime q)
    {b : ℕ} (hb : b < p) :
    ∃ r : Fin p, (r.val = 0 ↔ b = p-1) ∧ ∀ (c : ℕ) (t : I),
      sheet p q r (RudolphSurface7AGrid.point p q 0 b c t).2 ∧
      sheet p q ((r.val+1)%p) (spin p q q (RudolphSurface7AGrid.point p q 0 b c t)).2 := by
  let z := cis (((b:ℝ)+1)/p)
  have zp : z ^ p = 1 := by
    rw [show z = _ from rfl,turn_div _ hp,cis_add,cis_nat,show cis 1 = 1 by simpa using cis_nat 1,one_mul]
  obtain ⟨r,hr⟩ := ((rotors hp cop).2 z).mp zp
  refine ⟨r,?_,?_⟩
  · have z0 : rotor p q 0 = 1 := by simp [rotor,cis_zero]
    constructor
    · intro eq
      by_contra ne
      let v : Fin p := ⟨b+1,by omega⟩
      have e : cis (v.val/(p:ℝ)) = cis (r.val/(p:ℝ)) := by
        change cis (((b+1:ℕ):ℝ)/p) = _
        rw [Nat.cast_succ,← show rotor p q r.val = cis (((b:ℝ)+1)/p) from hr,
          eq,z0,Nat.cast_zero,zero_div,cis_zero]
      have bad := congrArg Fin.val (RudolphBookSlots.distinct hp e)
      change b+1 = r.val at bad
      omega
    intro e
    have zr : z = 1 := by
      unfold z
      rw [← Nat.cast_succ,show b.succ = p by omega,div_self (by positivity : (p:ℝ) ≠ 0)]
      simpa using cis_nat 1
    exact congrArg Fin.val ((rotors hp cop).1 (a₂ := ⟨0,hp⟩) (hr.trans (zr.trans z0.symm)))
  intro c t
  let rad := (1 - (cis t:ℂ))^((p:ℂ)⁻¹)
  have showSheet (a : ℕ) : sheet p q a ((rotor p q a:ℂ)*rad) := by
    rw [sheet,mul_pow,← Circle.coe_pow,rotorPow hp,Circle.coe_one,one_mul]
    unfold rad
    rw [cpow_nat_inv_pow _ hp.ne']
  have eq : (RudolphSurface7AGrid.point p q 0 b c t).2 = (rotor p q r:ℂ)*rad := by
    simp [RudolphSurface7AGrid.point,hr,z,rad]
  rw [eq]
  refine ⟨showSheet _,?_⟩
  have next : (spin p q q (RudolphSurface7AGrid.point p q 0 b c t)).2 = (rotor p q ((r.val+1)%p):ℂ)*rad := by
    simp only [spin,eq,rotor_period hp]
    simp [rotor,mul_add,add_div,cis_add,mul_left_comm,mul_assoc]
  rw [next]
  exact showSheet _

theorem probe : Probe_Stmt := by
  intro p q pp pq cop C
  have hp : 0 < p := by omega
  have hq : 0 < q := by omega
  let a := cis ((1/2)/(q:ℝ))
  have aq : (a:ℂ)^q = -1 := by rw [← Circle.coe_pow,turn_div _ hq,half]
  obtain ⟨H,hi,hc⟩ := interp (by decide : 0 < 1) hq (Nat.coprime_one_left _) a aq C
  let B : Fin (p-1) := ⟨0,by omega⟩
  obtain ⟨f,hf⟩ := slopes B
  obtain ⟨F,hF⟩ := sector hp cop f H hi
  obtain ⟨T,inner,rigid⟩ := shift hp hq cop
  refine ⟨⟨fun x => F x / F (T x),by fun_prop⟩,?_,?_⟩
  · intro x hx
    change F x / F (T x) = 1
    rcases hx with edge|edge
    · have one (x : layer p q) (e : ‖x.val.val.2‖ = 4) : F x = 1 := by
        obtain ⟨i,hi⟩ := hasSheet hp cop x.val.val.2
        rw [hF x i hi,cutoff_zero (by linarith),zero_mul,mul_zero,cis_zero]
      rw [one x edge,one (T x) (by rw [rigid x (edge_body hp edge),spin_norm,edge]),div_one]
    rw [inner x edge,div_self']
  intro b c hb hc'
  let u : Edge ℝ := ⟨fun t => (level p b:ℝ) * H (axis q c t),by fun_prop⟩
  refine ⟨u,?_,?_⟩
  · have eq0 : axis q c 0 = vertex 1 q a c := by simp [axis,vertex,rotor,a,add_div,cis_add,cis_zero]
    have eq1 : axis q c 1 = vertex 1 q a (c+1) := by
      simp only [axis,vertex,rotor,a,ContinuousMap.coe_mk,show ((1:I):ℝ) = 1 from rfl,
        Nat.cast_succ,← cis_add,← add_div]
      congr 2;ring
    let j : Fin (q-1) := ⟨c,by omega⟩
    have ej := hc j
    simp only [Fin.ext_iff,show j.val = c from rfl] at ej
    simp only [u,ContinuousMap.coe_mk,eq0,eq1,← mul_sub,ej]
    change _ * (if c = C.val then (1:ℝ) else 0) = _
    split <;> simp
  intro t y hy
  obtain ⟨r,zero,law⟩ := sheetAt hp hq cop hb
  let d : Fin p := ⟨(r.val+1)%p,Nat.mod_lt _ hp⟩
  have big : 1/2 ≤ ‖value p q y.val.val‖ := by
    rw [hy,(layerPoint hp hq b c t).1,norm_one];norm_num
  have ht : (T y).val.val = spin p q q (RudolphSurface7AGrid.point p q 0 b c t) := by rw [rigid y big,hy]
  have cl := (layerPoint hp hq b c t).2.1
  have ks := cutoff_one cl
  have kt : cutoff (T y).val.val.2 = 1 := cutoff_one (by rw [ht,spin_norm];exact cl)
  have a1 : (T y).val.val.1 = axis q c t := by
    rw [ht,spin,div_self (by positivity : (q:ℝ) ≠ 0),show cis 1 = 1 by simpa using cis_nat 1,one_mul]
    simp [RudolphSurface7AGrid.point,axis]
  change F y / F (T y) = cis ((level p b:ℝ) * H (axis q c t))
  rw [hF _ _ (by rw [hy];exact (law c t).1 : sheet p q r y.val.val.2),
    hF _ _ (by rw [ht];exact (law c t).2 : sheet p q d (T y).val.val.2),
    hy,ks,kt,a1,show (RudolphSurface7AGrid.point p q 0 b c t).1 = axis q c t by simp [RudolphSurface7AGrid.point,axis],
    one_mul,← cis_sub,← sub_mul,← Int.cast_sub,hf _ _ rfl]
  simp [RudolphHandles5Probe.slope,B,zero,level]

end Frontier.RudolphSurface7FProbe
end

