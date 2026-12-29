module

public import Frontier.RudolphCapPage.Statements
public import Frontier.RudolphPageTower.Proofs
public import Frontier.RudolphDiskGluing.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphCapPage
open Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphMonodromy
  Frontier.RudolphSmooth Frontier.RudolphDiskGluing Frontier.RudolphDiskExterior
  Frontier.RudolphFilled Frontier.RudolphTube Frontier.RudolphCircle
open scoped unitInterval
noncomputable section

variable {d : Loop} {e : OpenPartialHomeomorph E E} {a r : ℝ}
  {φ : C(↥(outer e a),Circle)} {F : Motion ↥(outer e a)}

variable {s : Bool}

private def unit : ↥circle1 := ⟨1,by simp [circle1]⟩

private theorem cycle (s : Bool) (x : Circle) : orient s (orient s x) = x := by
  cases s <;> simp [orient]

private theorem flat (s : Bool) : orient s 1 = 1 := by
  cases s <;> simp [orient]

private theorem base (s : Bool) (z : ↥disk2) : phase s (z,unit) = 1 :=
  flat s

private theorem phase_roll (s : Bool) (t : ℝ) (p : Solid) :
    phase s (roll s t p) = cis t * phase s p := cycle s _

private theorem rev (s : Bool) (u : I) :
    (orient s (cis (-(u:ℝ))) : ℂ) = RudolphMeridian.angle s u := by
  have eq : cis (-(u:ℝ)) = (turn u)⁻¹ := by
    change Circle.exp (-(u:ℝ) * (2 * Real.pi)) = (Circle.exp (2 * Real.pi * (u:ℝ)))⁻¹
    rw [neg_mul,mul_comm (u:ℝ),Circle.exp_neg]
  rw [eq]
  cases s
  · exact Circle.coe_inv_eq_conj _
  · exact congrArg (fun z : Circle => (z:ℂ)) (inv_inv _)

private theorem starts (s : Bool) (p : Solid) : roll s 0 p = p := by
  refine Prod.ext rfl ?_
  apply Subtype.ext
  change (orient s (cis 0 * phase s p) : ℂ) = p.2.val
  rw [cis_zero,one_mul]
  let z : Circle := ⟨p.2.val,by
    change p.2.val ∈ Metric.sphere (0:ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right]
    exact p.2.property⟩
  exact congrArg (fun z : Circle => (z:ℂ)) (cycle s z)

private theorem action (s : Bool) (t u : ℝ) (p : Solid) :
    roll s t (roll s u p) = roll s (t+u) p := by
  refine Prod.ext rfl ?_
  apply Subtype.ext
  change (orient s (cis t * phase s (roll s u p)) : ℂ) =
    (orient s (cis (t+u) * phase s p) : ℂ)
  rw [phase_roll,cis_add,mul_assoc]

private theorem fixed (s : Bool) (p : Solid) : roll s 1 p = p := by
  have eq : cis 1 = cis 0 := by simpa [cis_zero] using cis_int 1
  refine Eq.trans ?_ (starts s p)
  refine Prod.ext rfl ?_
  exact Subtype.ext (congrArg (fun z => (orient s (z * phase s p) : ℂ)) eq)

private theorem foot (s : Bool) (z : ↥disk2) (t a : ℝ) :
    coord a true (roll s t (z,unit)) = (z.val,(a:ℂ) * (orient s (cis t) : ℂ)) := by
  change (z.val,a • (orient s (cis t * phase s (z,unit)) : ℂ)) = _
  rw [base,mul_one,Complex.real_smul]

private theorem home (a : ℝ) (z : ↥disk2) :
    coord a true (z,unit) = (z.val,(a:ℂ)) := by
  change (z.val,a • (1:ℂ)) = _
  rw [Complex.real_smul,mul_one]

private theorem phase_cont (s : Bool) : Continuous (phase s) := by
  have ho : Continuous (orient s) := by
    cases s
    · exact continuous_id
    · exact continuous_inv
  exact ho.comp ((continuous_subtype_val.comp continuous_snd).subtype_mk _)

private theorem roll_cont (s : Bool) : Continuous (fun t : Solid × ℝ => roll s t.2 t.1) := by
  have hc := phase_cont s
  have ho : Continuous (orient s) := by
    cases s
    · exact continuous_id
    · exact continuous_inv
  unfold roll
  fun_prop

structure Pasting (d : Loop) (e : OpenPartialHomeomorph E E) (a : ℝ) where
  i : C(↥(outer e a),↥(full d e a))
  j : C(Solid,↥(full d e a))
  left : ∀ x, (i x).val.val = x.val
  right : ∀ p, (j p).val.val = e (coord a true p)
  cover : ∀ y, (∃ x, y = i x) ∨ ∃ p, y = j p
  glue : ∀ {Z : Type} [TopologicalSpace Z] (f : C(↥(outer e a),Z)) (g : C(Solid,Z)),
    (∀ x p, p.1.val ∈ circle1 → x.val = e (coord a true p) → f x = g p) →
    ∃ q : C(↥(full d e a),Z), (∀ x, q (i x) = f x) ∧ ∀ p, q (j p) = g p


private theorem paste (T : Tube d e r) (ha : 0 < a) (lt : a < r) :
    Nonempty (Pasting d e a) := by
  obtain ⟨_,hc,sub,_⟩ := RudolphDiskExterior.boundary _ _ _ T _ ha lt
  obtain ⟨Φ,hl,hr⟩ := RudolphDiskGluing.gluing _ _ _ T _ ha lt true
  let Y := ↥(full d e a)
  let Q := Quot (attach e a true)
  let toQ : C(Y,Q) := ⟨fun y => Φ.symm ⟨y.val.val,y.property⟩,by unfold Y; fun_prop⟩
  let fromQ : C(Q,Y) := ⟨fun y =>
    ⟨⟨(Φ y).val,sub (hc.isClosed.frontier_subset (Φ y).property)⟩,(Φ y).property⟩,by fun_prop⟩
  have inv (y : Y) : fromQ (toQ y) = y := by
    apply Subtype.ext
    apply Subtype.ext
    change (Φ (Φ.symm ⟨y.val.val,y.property⟩)).val = y.val.val
    rw [Φ.apply_symm_apply]
  have sec (q : Q) : toQ (fromQ q) = q := Φ.symm_apply_apply _
  let p : C(Pieces e a,Y) := ⟨fun x => fromQ (Quot.mk _ x),
    fromQ.continuous.comp continuous_quot_mk⟩
  let i : C(↥(outer e a),Y) := ⟨fun y => p (.inl y),by fun_prop⟩
  let j : C(Solid,Y) := ⟨fun y => p (.inr y),by fun_prop⟩
  refine ⟨⟨i,j,hl,hr,?_,?_⟩⟩
  · intro y
    obtain ⟨q,eq⟩ := Quot.exists_rep (toQ y)
    have he : y = p q := (inv _).symm.trans (congrArg fromQ eq.symm)
    cases q with
    | inl x => exact Or.inl ⟨x,he⟩
    | inr x => exact Or.inr ⟨x,he⟩
  · intro Z _ f g match'
    let val := Sum.elim (⇑f) (⇑g)
    have good (x y : Pieces e a) (he : attach e a true x y) : val x = val y := by
      obtain ⟨x,y,hy,ex,rfl,rfl⟩ := he
      exact match' x y hy ex
    let L : C(Q,Z) := ⟨Quot.lift val good,continuous_quot_lift good
      (continuous_sumElim.mpr ⟨f.continuous,g.continuous⟩)⟩
    exact ⟨L.comp toQ,fun x => congrArg L (sec (Quot.mk _ (.inl x))),
      fun y => congrArg L (sec (Quot.mk _ (.inr y)))⟩

structure Pasted (P : Pasting d e a) (s : Bool) (φ : C(↥(outer e a),Circle))
    (F : Motion ↥(outer e a)) where
  Φ : C(↥(full d e a),Circle)
  M : Motion ↥(full d e a)
  lphase : ∀ x, Φ (P.i x) = φ x
  rphase : ∀ p, Φ (P.j p) = phase s p
  lmotion : ∀ t x, M.go (t,P.i x) = P.i (F.go (t,x))
  rmotion : ∀ t p, M.go (t,P.j p) = P.j (roll s t p)


private theorem glueMotion (P : Pasting d e a) (hf : Matches s φ F) :
    Nonempty (Pasted P s φ F) := by
  obtain ⟨Φ,l,r⟩ := P.glue φ ⟨phase s,phase_cont s⟩
    (fun x p hp eq => (hf.2 x p hp eq).1)
  let f : C(↥(outer e a) × ℝ,↥(full d e a)) :=
    ⟨fun u => P.i (F.go (u.2,u.1)),by fun_prop⟩
  let g : C(Solid × ℝ,↥(full d e a)) :=
    ⟨fun u => P.j (roll s u.2 u.1),P.j.continuous.comp (roll_cont s)⟩
  have compat (x : ↥(outer e a)) (p : Solid) (hp : p.1.val ∈ circle1)
      (eq : x.val = e (coord a true p)) : f.curry x = g.curry p := by
    apply ContinuousMap.ext
    intro t
    apply Subtype.ext
    apply Subtype.ext
    change (P.i (F.go (t,x))).val.val = (P.j (roll s t p)).val.val
    rw [P.left,P.right]
    exact (hf.2 x p hp eq).2 t
  obtain ⟨motion,li,rj⟩ := P.glue f.curry g.curry compat
  let G : C(ℝ × ↥(full d e a),↥(full d e a)) :=
    ⟨fun u => motion.uncurry (u.2,u.1),by fun_prop⟩
  have left (t x) : G (t,P.i x) = P.i (F.go (t,x)) :=
    DFunLike.congr_fun (li x) t
  have right (t p) : G (t,P.j p) = P.j (roll s t p) :=
    DFunLike.congr_fun (rj p) t
  have begin' (y) : G (0,y) = y := by
    rcases P.cover y with ⟨x,rfl⟩|⟨p,rfl⟩
    · rw [left,F.start]
    · rw [right,starts]
  have run (t u y) : G (t,G (u,y)) = G (t+u,y) := by
    rcases P.cover y with ⟨x,rfl⟩|⟨p,rfl⟩
    · rw [left,left,left,F.add]
    · rw [right,right,right,action]
  exact ⟨⟨Φ,⟨G,begin',run⟩,l,r,left,right⟩⟩

variable {P : Pasting d e a}

private theorem advancing (E : Pasted P s φ F) (hf : Matches s φ F) : Advances E.Φ E.M := by
  intro t y
  rcases P.cover y with ⟨x,rfl⟩|⟨p,rfl⟩
  · rw [E.lmotion,E.lphase,E.lphase,hf.1]
  · rw [E.rmotion,E.rphase,E.rphase,phase_roll]

private theorem marked (E : Pasted P s φ F) (hf : Matches s φ F)
    {x : ↥(complement d)} (t : Path x x)
    (ht : ∀ u, (t u).val = e (1,(a:ℂ) * RudolphMeridian.angle s u)) :
    Based t E.Φ E.M := by
  let z : ↥disk2 := ⟨1,by simp [disk2]⟩
  let y := P.j (z,unit)
  have ht' (u : I) : (E.M.go (-(u:ℝ),y)).val = t u := by
    apply Subtype.ext
    unfold y
    rw [E.rmotion,P.right,foot,rev,ht]
  have eq := ht' 0
  change (E.M.go (-(0:ℝ),y)).val = t 0 at eq
  rw [neg_zero,E.M.start,t.source] at eq
  have hx : x ∈ full d e a := eq ▸ y.property
  have same : (⟨x,hx⟩ : ↥(full d e a)) = y := Subtype.ext eq.symm
  refine ⟨advancing E hf,hx,?_,?_⟩
  · rw [same,E.rphase]
    exact base _ _
  · intro u
    rw [same]
    exact ht' u


private theorem phase_one (s : Bool) (p : Solid) (hp : phase s p = 1) :
    p = (p.1,unit) := by
  refine Prod.ext rfl ?_
  apply Subtype.ext
  have eq := congrArg (orient s) hp
  rw [flat] at eq
  let z : Circle := ⟨p.2.val,by
    change p.2.val ∈ Metric.sphere (0:ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right]
    exact p.2.property⟩
  exact congrArg (fun y : Circle => (y:ℂ)) ((cycle s z).symm.trans eq)

private theorem compactOuter (T : Tube d e r) (ha : 0 < a) (lt : a < r) :
    IsCompact (outer e a) := by
  have cr : Continuous radiusSq := by unfold radiusSq; fun_prop
  have cl : IsClosed sphere3 := isClosed_eq cr continuous_const
  have eq : outer e a = exterior e a ∩ sphere3 :=
    Set.ext fun _ => ⟨fun y => ⟨⟨le_of_eq y.1,y.2⟩,y.1⟩,fun y => ⟨y.2,y.1.2⟩⟩
  rw [eq]
  exact (RudolphDiskExterior.boundary _ _ _ T _ ha lt).2.1.inter_right cl

private theorem capped (T : Tube d e r) (ha : 0 < a) (lt : a < r) (E : Pasted P s φ F) :
    ∃ b : Quot (bindRim e a φ) ≃ₜ ↥(page E.Φ),
      (∀ x, (b (Quot.mk _ (.inl x))).val = P.i x.val) ∧
      ∀ z, (b (Quot.mk _ (.inr z))).val = P.j (z,unit) := by
  let l : C(↥(page φ),↥(page E.Φ)) := ⟨fun x =>
    ⟨P.i x.val,(E.lphase x.val).trans x.property⟩,by fun_prop⟩
  let u : C(↥disk2,↥(page E.Φ)) := ⟨fun z =>
    ⟨P.j (z,unit),(E.rphase _).trans (base s _)⟩,by fun_prop⟩
  have lx (x) : (l x).val.val.val = x.val.val := P.left _
  have uz (z) : (u z).val.val.val = e (z.val,(a:ℂ)) := by
    change (P.j (z,unit)).val.val = _
    rw [P.right,home]
  have src (z : ↥disk2) : (z.val,(a:ℂ)) ∈ e.source := by
    apply T.band
    refine ⟨z.property,?_⟩
    change (a:ℂ) ∈ Metric.closedBall (0:ℂ) r
    rw [Metric.mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_of_nonneg ha.le]
    exact lt.le
  let map := Sum.elim (⇑l) (⇑u)
  have respects (x y) (eq : bindRim e a φ x y) : map x = map y := by
    obtain ⟨z,w,_,he,rfl,rfl⟩ := eq
    exact Subtype.ext (Subtype.ext (Subtype.ext ((lx z).trans (he.trans (uz w).symm))))
  let Q := Quot.lift map respects
  have joint {x z} (eq : l x = u z) :
      Quot.mk (bindRim e a φ) (.inl x) = Quot.mk _ (.inr z) := by
    have he : x.val.val = e (z.val,(a:ℂ)) := by rw [← lx,eq,uz]
    exact Quot.sound ⟨x,z,(T.sphere _ (src z)).mp (he ▸ x.val.property.1),he,rfl,rfl⟩
  have bij : Function.Bijective Q := by
    constructor
    · intro x y eq
      obtain ⟨x,rfl⟩ := Quot.exists_rep x
      obtain ⟨y,rfl⟩ := Quot.exists_rep y
      change map x = map y at eq
      cases x with
      | inl x =>
        cases y with
        | inl y =>
          change l x = l y at eq
          have hxy : x.val.val = y.val.val := by rw [← lx,← lx,eq]
          rw [show x = y from Subtype.ext (Subtype.ext hxy)]
        | inr z => exact joint eq
      | inr z =>
        cases y with
        | inl y => exact (joint eq.symm).symm
        | inr w =>
          change u z = u w at eq
          have hzw : e (z.val,(a:ℂ)) = e (w.val,(a:ℂ)) := by rw [← uz,← uz,eq]
          have p := e.injOn (src z) (src w) hzw
          rw [show z = w from Subtype.ext (congrArg Prod.fst p)]
    · intro y
      have h : E.Φ y.val = 1 := y.property
      rcases P.cover y.val with ⟨x,hx⟩|⟨p,hp⟩
      · rw [hx,E.lphase] at h
        exact ⟨Quot.mk _ (.inl ⟨x,h⟩),Subtype.ext hx.symm⟩
      · rw [hp,E.rphase] at h
        exact ⟨Quot.mk _ (.inr p.1),Subtype.ext (hp.trans (congrArg P.j
          (phase_one _ _ h))).symm⟩
  let _ : CompactSpace ↥(outer e a) := isCompact_iff_compactSpace.mp (compactOuter T ha lt)
  let _ : CompactSpace ↥(page φ) := isCompact_iff_compactSpace.mp
    ((isClosed_singleton.preimage φ.continuous).isCompact)
  let _ : CompactSpace ↥disk2 := isCompact_iff_compactSpace.mp
    (by simpa [disk2,Metric.closedBall] using isCompact_closedBall (0:ℂ) 1)
  have cq : Continuous (Equiv.ofBijective Q bij) :=
    continuous_quot_lift respects (l.continuous.sumElim u.continuous)
  exact ⟨cq.homeoOfEquivCompactToT2,fun _ => rfl,fun _ => rfl⟩

theorem cap : Cap_Stmt := by
  intro d e r a T ha lt s φ F hf
  obtain ⟨P⟩ := paste T ha lt
  obtain ⟨E⟩ := glueMotion P hf
  obtain ⟨b,bl,br⟩ := capped T ha lt E
  refine ⟨E.Φ,E.M,advancing E hf,fun t => marked E hf t,b,?_,?_,?_⟩
  · intro x t
    rw [bl,E.lmotion,P.left]
  · intro z t
    rw [br,E.rmotion,P.right,foot]
  · intro z
    rw [br,E.rmotion,fixed]

end
end Frontier.RudolphCapPage
