module

public import Frontier.RudolphBookAnnuli.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex
open Frontier.RudolphPhase Frontier.RudolphFlight

open Frontier.RudolphPatternChart Frontier.RudolphBookGlue

open Frontier.RudolphPatternFlow Frontier.RudolphSmooth

open Frontier.RudolphBookSatellite Frontier.RudolphLongitude

open Frontier.RudolphBookBasis Frontier.RudolphSmoothBranch Frontier.RudolphSmoothBraids
open Frontier.RudolphSmoothProfile Filter Topology

open Frontier.RudolphBookNest Frontier.RudolphContact

open Frontier.RudolphNestedLead Frontier.RudolphDisplacement Frontier.RudolphCableChain
open Frontier.RudolphSmoothDetour

open Frontier.RudolphNestedLink
open scoped ComplexConjugate

open Frontier.RudolphSignedBook Frontier.RudolphDiskExterior Frontier.RudolphDiskGluing
open Frontier.RudolphCapPage

open Frontier.RudolphBookScale Frontier.RudolphBookTrace Frontier.RudolphBookSum
open Frontier.RudolphFilled

open Frontier.RudolphBookActual

open Frontier.RudolphBookSlots
namespace Frontier.RudolphBookAnnuli

theorem endpoints : Endpoints_Stmt := by
  intro p q b s r
  constructor <;> intro h <;> rw [rate,h] <;> congr 1 <;> ring

theorem positive (r : Radial) : 0 < r.val := lt_of_lt_of_le (by norm_num) r.property.1

theorem norm (r : Radial) (v : Circle) : ‖(r.val:ℂ)*v‖ = r.val := by
  rw [norm_mul,Circle.norm_coe,mul_one,norm_real,Real.norm_of_nonneg (positive r).le]

theorem unit (r : Radial) (v : Circle) : direction ((r.val:ℂ)*v) = v := by
  apply Circle.ext
  have nz := ofReal_ne_zero.mpr (positive r).ne'
  rw [direction_val (mul_ne_zero nz (Circle.coe_ne_zero _)),norm,mul_div_cancel_left₀ _ nz]

theorem coord (s : Bool) (v z : Circle) (r : Radial) :
    (longitude s z,(r.val:ℂ)*v) ∈ annulus := by
  change ‖(r.val:ℂ)*v‖ ≤ 1/2 ∧ 1/4 ≤ ‖(r.val:ℂ)*v‖
  rw [norm]
  exact ⟨r.property.2,r.property.1⟩

variable {p q n : ℕ} {c : Circle}

theorem loc_value (hp : 0 < p) (q : ℕ) (s : Bool) (v z : Circle) (r : Radial) :
    value p q (location p q s v z r) = (r.val:ℂ)*v :=
  (normal_value hp q (x := (longitude s z,(r.val:ℂ)*v)) (coord s v z r).1).1

theorem belongs (hp : 0 < p) (q : ℕ) (s : Bool) (v z : Circle) (r : Radial) :
    location p q s v z r ∈ shell p q := by
  refine ⟨in_tube hp q (coord s v z r).1,?_⟩
  change 1/4 ≤ ‖value p q (location p q s v z r)‖
  rw [loc_value hp,norm]
  exact r.property.1

def point (hp : 0 < p) (q : ℕ) (s : Bool) (v z : Circle) (r : Radial) : ↥(shell p q) :=
  ⟨_,belongs hp q s v z r⟩

theorem inject (hp : 0 < p) (cop : p.Coprime q) (s : Bool) (L : Slots n c) :
    Function.Injective (fun x : Rings n => point hp q s (L.label x.1) x.2.1 x.2.2) := by
  rintro ⟨i,z,r⟩ ⟨j,w,t⟩ e
  have eq : normal p q (longitude s z,(r.val:ℂ)*L.label i) =
      normal p q (longitude s w,(t.val:ℂ)*L.label j) := congrArg Subtype.val e
  have h := RudolphPatternChart.injective hp cop (coord _ _ _ _).1 (coord _ _ _ _).1 eq
  have hz : z = w := by
    have l : longitude s z = longitude s w := congrArg Prod.fst h
    cases s <;> simpa [longitude] using l
  have k : (r.val:ℂ)*L.label i = (t.val:ℂ)*L.label j := congrArg Prod.snd h
  have hr : r = t := Subtype.ext ((norm r _).symm.trans ((congrArg (fun z : ℂ => ‖z‖) k).trans (norm t _)))
  have hi : i = j := L.injective ((unit r _).symm.trans ((congrArg direction k).trans (unit t _)))
  rw [hi,hz,hr]

theorem cont (hp : 0 < p) (q : ℕ) (s : Bool) (L : Slots n c) :
    Continuous (fun x : Rings n => point hp q s (L.label x.1) x.2.1 x.2.2) := by
  let f := fun x : Rings n => (longitude s x.2.1,(x.2.2.val:ℂ)*L.label x.1)
  have cl : Continuous L.label := continuous_of_discreteTopology
  have co : Continuous (longitude s) := by
    cases s
    · exact continuous_inv
    · exact continuous_id
  have cf : Continuous f := by unfold f; fun_prop
  have cm (x) : f x ∈ solid (1/2) := (coord s _ _ _).1
  exact ((continuousOn_iff_continuous_domRestrict.mp (normal_cont p q)).comp
    (cf.subtype_mk cm)).subtype_mk _

theorem twist (p q : ℕ) (b t : ℝ) (s : Bool) (v z : Circle) (r : Radial) :
    RudolphPatternChart.roll (speed p q b ((r.val:ℂ)*v)) t (longitude s z,(r.val:ℂ)*v) =
      (longitude s (cis (t * rate p q b s r) * z),(r.val:ℂ)*(cis t*v : Circle)) := by
  refine Prod.ext ?_ ?_
  · have k (u : ℝ) : cis (-u) = (cis u)⁻¹ := by rw [← zero_sub,cis_sub,cis_zero,one_div]
    rw [speed,norm]
    cases s
    · let d := (2 - 4 * r.val) * b + (4 * r.val - 1) * (1/(p*q:ℝ))
      change cis (t*d) * z⁻¹ = (cis (t*(-d)) * z)⁻¹
      rw [mul_neg,k,mul_inv,inv_inv]
    · rfl
  · simp only [RudolphPatternChart.roll,Circle.coe_mul,mul_left_comm]

theorem annuli : Annuli_Stmt := by
  intro X _ D n p q hn hp cop b C pat h s
  obtain ⟨i,inj,c,ph,mo⟩ := h
  obtain ⟨L⟩ := slots n hn c
  let f : C(Rings n,X) := i.comp ⟨_,cont hp q s L⟩
  have member (v z : Circle) (r : Radial) :
      D.phase (i (point hp q s v z r)) = c * v ^ n := by
    rw [ph,pat.phase]
    change c * direction (value p q (location p q s v z r)) ^ n = _
    rw [loc_value hp,unit]
  have move (k : ℕ) (j : Fin n) (z : Circle) (r : Radial) :
      D.flow.go (k,f (j,z,r)) = f (L.step^[k] j,cis ((k/(n:ℝ))*rate p q b s r) * z,r) := by
    let v := L.label j
    change D.flow.go (k,i (point hp q s v z r)) = i (point hp q s (L.label (L.step^[k] j))
      (cis ((k/(n:ℝ))*rate p q b s r) * z) r)
    rw [mo]
    apply congrArg i
    apply Subtype.ext
    rw [pat.collar _ _ (coord s v z r) rfl,twist,L.turn]
    rfl
  refine ⟨c,L,i,inj,f,inj.comp (inject hp cop s L),?_,?_,?_,move,?_⟩
  · rintro ⟨j,z,r⟩
    exact (member _ _ _).trans (L.one j)
  · intro j z r
    exact ⟨point hp q s (L.label j) z r,rfl,rfl⟩
  · intro v z r y e h
    have ey : y = point hp q s v z r := Subtype.ext e
    rw [ey,member] at h
    obtain ⟨j,eq⟩ := L.onto v h
    refine ⟨j,eq,?_⟩
    rw [ey,← eq]
    rfl
  intro j z r
  rw [move,L.cycle,div_self (by positivity : (n:ℝ) ≠ 0),one_mul]

end Frontier.RudolphBookAnnuli
end
