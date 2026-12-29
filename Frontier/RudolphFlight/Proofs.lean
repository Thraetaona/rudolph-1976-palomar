module

public import Frontier.RudolphFlight.Statements
public import Frontier.RudolphPhase.Proofs
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphFlight
open Frontier.RudolphPhase
open scoped unitInterval
noncomputable section

variable {X Y V : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace V]
  {A : Set X} {F : Motion ↥A} {p : Y → X} {h : Y → ℝ}
  {q : V → X} {k : V → ℝ}

theorem rise (F : Motion X) (hp : IsCoveringMap p) :
    ∃ G : Motion Y, ∀ t y, p (G.go (t,y)) = F.go (t,p y) := by
  let H : C(I × (ℝ × Y),X) :=
    ⟨fun a => F.go ((a.1:ℝ)*a.2.1,p a.2.2),by
      exact F.go.continuous.comp ((by fun_prop : Continuous
        (fun a : I × (ℝ × Y) => (a.1:ℝ)*a.2.1)).prodMk
          (hp.continuous.comp (continuous_snd.comp continuous_snd)))⟩
  let b : C(ℝ × Y,Y) := ⟨Prod.snd,continuous_snd⟩
  have init (y : ℝ × Y) : H (0,y) = p (b y) := by
    change F.go (0 * y.1,p y.2) = p y.2
    rw [zero_mul,F.start]
  let G := hp.liftHomotopy H b init
  have lift (u : I) (v : ℝ) (y) : p (G (u,v,y)) = F.go ((u:ℝ)*v,p y) :=
    congr_fun (hp.liftHomotopy_lifts H b init) (u,v,y)
  let g : C(ℝ × Y,Y) := ⟨fun a => G (1,a),by fun_prop⟩
  have proj (v : ℝ) (y) : p (g (v,y)) = F.go (v,p y) := by
    have e := lift 1 v y
    rw [show ((1:I):ℝ) = 1 from rfl,one_mul] at e
    exact e
  have start (y) : g (0,y) = y := by
    have eq := hp.const_of_comp (show Continuous (fun u : I => G (u,0,y)) by fun_prop)
      (fun s t => by simp only [lift,mul_zero]) 1 0
    exact eq.trans (hp.liftHomotopy_zero H b init (0,y))
  refine ⟨⟨g,start,?_⟩,proj⟩
  intro t u y
  refine congr_fun (hp.eq_of_comp_eq
    (show Continuous (fun s => g (s,g (u,y))) by fun_prop)
    (show Continuous (fun s => g (s+u,y)) by fun_prop)
    ?_ 0 ?_) t
  · ext1 s
    simp only [Function.comp_apply,proj,F.add]
  · rw [start,zero_add]

theorem make (G : Motion ↥(p ⁻¹' A))
    (proj : ∀ t y, A.restrictPreimage p (G.go (t,y)) = F.go (t,A.restrictPreimage p y))
    (time : ∀ t y, h (G.go (t,y)).val = t + h y.val) (hc : Continuous h) :
    Nonempty (Lines F p h) := by
  let B := ↥(p ⁻¹' A)
  let J := ↥(level p A h)
  let inc : C(J,B) := ⟨fun y => ⟨y.val,y.property.1⟩,continuous_subtype_val.subtype_mk _⟩
  let arg : C(B,ℝ) := ⟨fun y => h y.val,hc.comp continuous_subtype_val⟩
  let norm : C(B,B) := ⟨fun y => G.go (-arg y,y),by fun_prop⟩
  have zero (y : B) : h (norm y).val = 0 := by
    change h (G.go (-h y.val,y)).val = 0
    rw [time,neg_add_cancel]
  let cut : C(B,J) := ⟨fun y => ⟨(norm y).val,(norm y).property,zero y⟩,
    (continuous_subtype_val.comp norm.continuous).subtype_mk _⟩
  let L : J × ℝ ≃ₜ B := {
    toFun := fun z => G.go (z.2,inc z.1)
    invFun := fun y => (cut y,arg y)
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop
    left_inv := by
      rintro ⟨y,t⟩
      have ht : arg (G.go (t,inc y)) = t :=
        (time t (inc y)).trans ((congrArg (t + ·) (show h (inc y).val = 0
          from y.property.2)).trans (add_zero _))
      apply Prod.ext _ ht
      apply Subtype.ext
      change (G.go (-arg (G.go (t,inc y)),G.go (t,inc y))).val = y.val
      rw [ht,G.add,neg_add_cancel,G.start]
      rfl
    right_inv := by
      intro y
      change G.go (arg y,G.go (-arg y,y)) = y
      rw [G.add,add_neg_cancel,G.start] }
  exact ⟨⟨G,proj,time,L,fun _ _ => rfl⟩⟩

theorem lift : Lift_Stmt := by
  intro X Y _ _ A φ F adv p hp h hc read
  obtain ⟨G,proj⟩ := rise F (hp.restrictPreimage A)
  apply make G proj _ hc
  intro t y
  have arg (u : ℝ) : cis (h (G.go (u,y)).val) = cis (u + h y.val) := by
    rw [cis_add,read y.val y.property,read _ (G.go (u,y)).property]
    change φ (A.restrictPreimage p (G.go (u,y))) = cis u * φ (A.restrictPreimage p y)
    rw [proj,adv]
  let v := fun u : ℝ => h (G.go (u,y)).val
  have cv : Continuous v := hc.comp (continuous_subtype_val.comp
    (G.go.continuous.comp (continuous_id.prodMk continuous_const)))
  have eq := Circle.isCoveringMap_exp.eq_of_comp_eq
    (cv.mul continuous_const) ((continuous_id.add continuous_const).mul continuous_const)
    (funext arg) 0 (by simp [v,G.start])
  exact mul_right_cancel₀ (by positivity : (2:ℝ)*Real.pi ≠ 0) (congr_fun eq t)

theorem Lines.atZero (L : Lines F p h) (y) : (L.product (y,0)).val = y.val := by
  rw [L.line,L.up.start]

theorem Lines.height (L : Lines F p h) (y v) : h (L.product (y,v)).val = v := by
  rw [L.line,L.time]
  exact (congrArg (v + ·) (show h y.val = 0 from y.property.2)).trans (add_zero _)

theorem Lines.base (L : Lines F p h) (y v) :
    p (L.product (y,v)).val = (F.go (v,⟨p y.val,y.property.1⟩)).val := by
  rw [L.line]
  exact congrArg Subtype.val (L.proj _ _)

theorem Lines.cancel (L : Lines F p h) {y z v w}
    (e : (L.product (y,v)).val = (L.product (z,w)).val) : y = z :=
  congrArg Prod.fst (L.product.injective (Subtype.ext e))

theorem unique (L : Lines F p h) (M : Lines F q k)
    {f : Y → V} {c : ℝ} {b b' : ↥(level p A h) → ↥(level q A k)}
    (h : Carries L M f c b) (h' : Carries L M f c b') : ∀ y, b y = b' y :=
  fun y => M.cancel ((h y 0).symm.trans (h' y 0))

theorem projects (L : Lines F p h) (M : Lines F q k)
    {f : Y → V} {c : ℝ} {b : ↥(level p A h) → ↥(level q A k)}
    (e : Carries L M f c b) (hf : ∀ y, q (f y) = p y) (y) :
    q (b y).val = (F.go (c,⟨p y.val,y.property.1⟩)).val := by
  have z := e y c
  rw [sub_self,M.atZero] at z
  rw [← z,hf,L.base]

theorem factor : Map_Stmt := by
  intro X Y V _ _ _ A F p h q k L M hq f c base shift
  let D := ↥(level p A h)
  let j : C(D,↥(q ⁻¹' A)) :=
    ⟨fun y => ⟨f y.val,by change q (f y.val) ∈ A; rw [base]; exact y.property.1⟩,
      by apply Continuous.subtype_mk; exact f.continuous.comp continuous_subtype_val⟩
  let m : C(D,↥(q ⁻¹' A)) := ⟨fun y => M.up.go (c,j y),by fun_prop⟩
  have height (y : D) : k (m y).val = 0 := by
    change k (M.up.go (c,j y)).val = 0
    rw [M.time]
    change c + k (f y.val) = 0
    rw [shift,show h y.val = 0 from y.property.2]
    ring
  let b : C(D,↥(level q A k)) := ⟨fun y => ⟨(m y).val,(m y).property,height y⟩,
    by apply Continuous.subtype_mk; exact continuous_subtype_val.comp m.continuous⟩
  have hb : Carries L M f c b := by
    intro y v
    rw [M.line]
    change _ = (M.up.go (v-c,M.up.go (c,j y))).val
    rw [M.up.add,sub_add_cancel]
    refine congr_fun (hq.eq_of_comp_eq
      (show Continuous (fun t : ℝ => f (L.product (y,t)).val) by fun_prop)
      (show Continuous (fun t : ℝ => (M.up.go (t,j y)).val) by fun_prop)
      ?_ 0 ?_) v
    · ext1 t
      simp only [Function.comp_apply,base,L.base]
      have eq : A.restrictPreimage q (j y) = ⟨p y.val,y.property.1⟩ := Subtype.ext (base _)
      exact congrArg Subtype.val ((M.proj t (j y)).trans
        (congrArg (fun z => F.go (t,z)) eq)).symm
    · rw [L.atZero,M.up.start]
      rfl
  exact ⟨b,hb,fun _ hb' => ContinuousMap.ext (unique L M hb' hb)⟩

theorem homeo : Homeo_Stmt := by
  intro X Y V _ _ _ A F p h q k L M hp hq f c base shift
  obtain ⟨b,hb,_⟩ := factor L M hq ⟨f,f.continuous⟩ c base shift
  obtain ⟨a,ha,_⟩ := factor M L hp ⟨f.symm,f.symm.continuous⟩ (-c)
    (fun y => (base (f.symm y)).symm.trans (congrArg q (f.apply_symm_apply y)))
    (fun y => by
      change h (f.symm y) = k y - -c
      have he := shift (f.symm y)
      rw [f.apply_symm_apply] at he
      linarith)
  change Carries L M f c b at hb
  change Carries M L f.symm (-c) a at ha
  let e : ↥(level p A h) ≃ₜ ↥(level q A k) := {
    toFun := b
    invFun := a
    continuous_toFun := b.continuous
    continuous_invFun := a.continuous
    left_inv := by
      intro y
      have eq := ha (b y) (0-c)
      rw [← hb,f.symm_apply_apply] at eq
      exact L.cancel eq.symm
    right_inv := by
      intro y
      have eq := hb (a y) (0- -c)
      rw [← ha,f.apply_symm_apply] at eq
      exact M.cancel eq.symm }
  exact ⟨e,hb,fun _ hb' => Homeomorph.ext (unique L M hb' hb)⟩

end
end Frontier.RudolphFlight
