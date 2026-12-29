module

public import Frontier.RudolphSmall.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphSmall
open scoped unitInterval Topology
open Frontier.RudolphSingular Frontier.RudolphCircle FreeAddCommGroup Set Filter
noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def lo (t : I) : I := ⟨(t:ℝ)/2,by constructor <;> linarith [t.2.1,t.2.2]⟩
def hi (t : I) : I := ⟨((t:ℝ)+1)/2,by constructor <;> linarith [t.2.1,t.2.2]⟩
@[fun_prop] theorem contLo : Continuous lo := by unfold lo; fun_prop
@[fun_prop] theorem contHi : Continuous hi := by unfold hi; fun_prop
theorem low : lo 0 = 0 := Subtype.ext (by simp [lo])
theorem high : hi 1 = 1 := Subtype.ext (by norm_num [hi])
theorem middle : hi 0 = lo 1 := Subtype.ext (by simp [hi,lo])
theorem across (s t : I) : lo s ≤ hi t := by
  change (s:ℝ)/2 ≤ ((t:ℝ)+1)/2
  linarith [s.2.2,t.2.1]
theorem ml : Monotone lo := by
  intro s t h
  change (s:ℝ) ≤ t at h
  change (s:ℝ)/2 ≤ (t:ℝ)/2
  linarith
theorem mh : Monotone hi := by
  intro s t h
  change (s:ℝ) ≤ t at h
  change ((s:ℝ)+1)/2 ≤ ((t:ℝ)+1)/2
  linarith

def L : C(I,I) := ⟨lo,contLo⟩
def H : C(I,I) := ⟨hi,contHi⟩
def d₁ : C₁ X →+ C₁ X := lift fun e => of (e.comp L) + of (e.comp H)
def dL0L1 : C(Δ2,Δ2) :=
  ⟨fun z => ⟨(lo z.val.1,lo z.val.2),ml z.property⟩,by fun_prop⟩
def dH0L1 : C(Δ2,Δ2) :=
  ⟨fun z => ⟨(hi z.val.1,lo z.val.2),across _ _⟩,by fun_prop⟩
def dH1L0 : C(Δ2,Δ2) :=
  ⟨fun z => ⟨(hi z.val.2,lo z.val.1),across _ _⟩,by fun_prop⟩
def dH0H1 : C(Δ2,Δ2) :=
  ⟨fun z => ⟨(hi z.val.1,hi z.val.2),mh z.property⟩,by fun_prop⟩
def d₂ : C₂ X →+ C₂ X := lift fun e =>
  of (e.comp dL0L1)
  + of (e.comp dH0L1)
  - of (e.comp dH1L0)
  + of (e.comp dH0H1)
def dL0L1L2 : C(Δ3,Δ3) :=
  ⟨fun z => ⟨(lo z.val.1,lo z.val.2.1,lo z.val.2.2),ml z.property.1,ml z.property.2⟩,by fun_prop⟩
def dH0L1L2 : C(Δ3,Δ3) :=
  ⟨fun z => ⟨(hi z.val.1,lo z.val.2.1,lo z.val.2.2),ml z.property.1,across _ _⟩,by fun_prop⟩
def dH1L0L2 : C(Δ3,Δ3) :=
  ⟨fun z => ⟨(hi z.val.2.1,lo z.val.1,lo z.val.2.2),ml (z.property.1.trans z.property.2),across _ _⟩,by fun_prop⟩
def dH2L0L1 : C(Δ3,Δ3) :=
  ⟨fun z => ⟨(hi z.val.2.2,lo z.val.1,lo z.val.2.1),ml z.property.2,across _ _⟩,by fun_prop⟩
def dH0H1L2 : C(Δ3,Δ3) :=
  ⟨fun z => ⟨(hi z.val.1,hi z.val.2.1,lo z.val.2.2),across _ _,mh z.property.2⟩,by fun_prop⟩
def dH0H2L1 : C(Δ3,Δ3) :=
  ⟨fun z => ⟨(hi z.val.1,hi z.val.2.2,lo z.val.2.1),across _ _,mh (z.property.1.trans z.property.2)⟩,by fun_prop⟩
def dH1H2L0 : C(Δ3,Δ3) :=
  ⟨fun z => ⟨(hi z.val.2.1,hi z.val.2.2,lo z.val.1),across _ _,mh z.property.1⟩,by fun_prop⟩
def dH0H1H2 : C(Δ3,Δ3) :=
  ⟨fun z => ⟨(hi z.val.1,hi z.val.2.1,hi z.val.2.2),mh z.property.1,mh z.property.2⟩,by fun_prop⟩
def d₃ : C₃ X →+ C₃ X := lift fun e =>
  of (e.comp dL0L1L2)
  + of (e.comp dH0L1L2)
  - of (e.comp dH1L0L2)
  + of (e.comp dH2L0L1)
  + of (e.comp dH0H1L2)
  - of (e.comp dH0H2L1)
  + of (e.comp dH1H2L0)
  + of (e.comp dH0H1H2)

theorem chain₁ (c : C₁ X) : boundary1 (d₁ c) = boundary1 c := by
  suffices h : boundary1.comp (d₁ (X := X)) = boundary1 from DFunLike.congr_fun h c
  apply lift_ext
  intro e
  simp only [AddMonoidHom.comp_apply,boundary1,d₁,lift_apply_of,map_add,ContinuousMap.comp_apply,
    L,H,ContinuousMap.coe_mk,low,middle,high]
  abel

theorem chain₂ (c : C₂ X) : boundary2 (d₂ c) = d₁ (boundary2 c) := by
  suffices h : boundary2.comp (d₂ (X := X)) = d₁.comp boundary2 from DFunLike.congr_fun h c
  apply lift_ext
  intro e
  simp only [AddMonoidHom.comp_apply,boundary2,d₂,d₁,lift_apply_of,map_add,map_sub,
    e01,e12,e02,L,H,dL0L1,dH0L1,dH1L0,dH0H1,ContinuousMap.comp,Function.comp_def,
    ContinuousMap.coe_mk,low,middle,high]
  abel

set_option maxHeartbeats 2000000 in
theorem chain₃ (c : C₃ X) : boundary3 (d₃ c) = d₂ (boundary3 c) := by
  suffices h : boundary3.comp (d₃ (X := X)) = d₂.comp boundary3 from DFunLike.congr_fun h c
  apply lift_ext
  intro e
  simp only [AddMonoidHom.comp_apply,boundary3,d₃,d₂,lift_apply_of,map_add,map_sub,
    f0,f1,f2,f3,dL0L1,dH0L1,dH1L0,dH0H1,
    dL0L1L2,dH0L1L2,dH1L0L2,dH2L0L1,dH0H1L2,dH0H2L1,dH1H2L0,dH0H1H2,
    ContinuousMap.comp,Function.comp_def,ContinuousMap.coe_mk,low,middle,high]
  abel
def bisect : Tri I :=
  ⟨fun z => ⟨((z.val.1:ℝ)+z.val.2)/2,by constructor <;>
    linarith [z.val.1.2.1,z.val.1.2.2,z.val.2.2.1,z.val.2.2.2]⟩, by fun_prop⟩
def h₁ : C₁ X →+ C₂ X := lift fun e => of (e.comp bisect)

theorem hom₁ (c : C₁ X) : boundary2 (h₁ c) = d₁ c - c := by
  have a : e01 bisect = L := by ext t; simp [bisect,e01,L,lo]
  have b : e12 bisect = H := by ext t; simp [bisect,e12,H,hi,add_comm]
  have e : e02 bisect = ContinuousMap.id _ := by ext t; simp [bisect,e02]
  suffices h : boundary2.comp (h₁ (X := X)) = d₁ - AddMonoidHom.id _ from DFunLike.congr_fun h c
  apply lift_ext
  intro u
  simp only [AddMonoidHom.comp_apply,AddMonoidHom.sub_apply,AddMonoidHom.id_apply,
    d₁,h₁,boundary2,lift_apply_of]
  change of (u.comp (e01 bisect)) + of (u.comp (e12 bisect)) - of (u.comp (e02 bisect)) = _
  rw [a,b,e]; rfl

theorem h₁_nat (p : C(X,Y)) (c : C₁ X) : h₁ (push₁ p c) = push₂ p (h₁ c) := by
  suffices h : h₁.comp (push₁ p) = (push₂ p).comp h₁ from DFunLike.congr_fun h c
  apply lift_ext
  intro u
  change h₁ (of (p.comp u)) = push₂ p (h₁ (of u))
  simp only [h₁,lift_apply_of]
  rfl

theorem d₂_nat (p : C(X,Y)) (c : C₂ X) : d₂ (push₂ p c) = push₂ p (d₂ c) := by
  suffices h : d₂.comp (push₂ p) = (push₂ p).comp d₂ from DFunLike.congr_fun h c
  apply lift_ext
  intro u
  change d₂ (of (p.comp u)) = push₂ p (d₂ (of u))
  simp only [d₂,lift_apply_of,map_add,map_sub]
  rfl

def v₀ : Δ2 := ⟨(0,0),le_rfl⟩
def blow : (ContinuousMap.const Δ2 v₀).Homotopy (ContinuousMap.id Δ2) where
  toFun z := ⟨(z.1 * z.2.val.1, z.1 * z.2.val.2),
      show (z.1:ℝ) * z.2.val.2 ≤ (z.1:ℝ) * z.2.val.1 from
        mul_le_mul_of_nonneg_left z.2.property z.1.property.1⟩
  continuous_toFun := by fun_prop
  map_zero_left := by intro z; simp [v₀]
  map_one_left := by intro z; simp

/-- A universal correction on a single geometric triangle. -/
theorem correction : ∃ w : C₃ Δ2, let b := of (ContinuousMap.id Δ2)
    boundary3 w = d₂ b - b - h₁ (boundary2 b) := by
  apply contract₂ v₀ blow
  rw [map_sub,map_sub,chain₂,hom₁,sub_self]

def h₂ : C₂ X →+ C₃ X := lift fun e => push₃ e correction.choose

theorem hom₂ (c : C₂ X) : boundary3 (h₂ c) = d₂ c - c - h₁ (boundary2 c) := by
  suffices h : boundary3.comp (h₂ (X := X)) = d₂ - AddMonoidHom.id _ - h₁.comp boundary2 from
    DFunLike.congr_fun h c
  apply lift_ext
  intro u
  simp only [AddMonoidHom.comp_apply,AddMonoidHom.sub_apply,AddMonoidHom.id_apply,h₂,lift_apply_of]
  rw [natural₃,correction.choose_spec,map_sub,map_sub,← d₂_nat,← h₁_nat,← natural₂]
  rfl

theorem h₂_nat (p : C(X,Y)) (c : C₂ X) : h₂ (push₂ p c) = push₃ p (h₂ c) := by
  suffices h : h₂.comp (push₂ p) = (push₃ p).comp h₂ from DFunLike.congr_fun h c
  apply lift_ext
  intro u
  change h₂ (of (p.comp u)) = push₃ p (h₂ (of u))
  simp only [h₂,lift_apply_of]
  exact map_comp_apply (f := fun z => u.comp z) (g := fun z => p.comp z) correction.choose

theorem halfLo (s t : I) : dist (lo s) (lo t) = 1/2 * dist s t := by
  simp only [Subtype.dist_eq,Real.dist_eq,lo,← sub_div,abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  ring

theorem halfHi (s t : I) : dist (hi s) (hi t) = 1/2 * dist s t := by
  simp only [Subtype.dist_eq,Real.dist_eq,hi,← sub_div,add_sub_add_right_eq_sub,
    abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  ring

theorem bd (s t : I) : dist s t ≤ 1 := by
  rw [Subtype.dist_eq,Real.dist_eq,abs_le]
  constructor <;> linarith [s.2.1,s.2.2,t.2.1,t.2.2]

theorem twoDist (s t : Δ2) : dist s t =
    max (dist s.val.1 t.val.1) (dist s.val.2 t.val.2) := by
  rw [Subtype.dist_eq,Prod.dist_eq]

theorem threeDist (s t : Δ3) : dist s t =
    max (dist s.val.1 t.val.1) (max (dist s.val.2.1 t.val.2.1) (dist s.val.2.2 t.val.2.2)) := by
  rw [Subtype.dist_eq,Prod.dist_eq,Prod.dist_eq]

section
variable {D : Type} [MetricSpace D]

def Shrinks (d : AddMonoid.End (FreeAddCommGroup C(D,X))) : Prop :=
  ∀ (f : C(D,X)) (R : AddSubgroup (FreeAddCommGroup C(D,X))),
    (∀ p : C(D,D), (∀ s t, dist (p s) (p t) = 1/2 * dist s t) → of (f.comp p) ∈ R) →
    d (of f) ∈ R

theorem tiny (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (h : U ∪ V = univ)
    [CompactSpace D] (b : D) (diam : ∀ x y : D, dist x y ≤ 1)
    (d : AddMonoid.End (FreeAddCommGroup C(D,X))) (hd : Shrinks d)
    (z : FreeAddCommGroup C(D,X)) :
    ∀ᶠ n : ℕ in atTop, (d ^ n) z ∈ small U V D := by
  let W : Bool → Set X := fun i => if i then U else V
  have aux (n : ℕ) (f : C(D,X)) (ht : ∀ x : D, ∃ i, ∀ y, dist y x ≤ (1/2)^n → f y ∈ W i) :
      (d ^ n) (of f) ∈ small U V D := by
    induction n generalizing f with
    | zero =>
      obtain ⟨i,hi⟩ := ht b
      let a : C(D, W i) := ⟨fun t => ⟨f t,hi t (by rw [pow_zero]; exact diam _ _)⟩,
        by fun_prop⟩
      have hm : of f ∈ (FreeAddCommGroup.map (fun w : C(D,W i) => (incl (W i)).comp w)).range :=
        ⟨of a,rfl⟩
      rw [pow_zero,AddMonoid.End.one_apply]
      cases i
      · exact (le_sup_right : _ ≤ small U V D) hm
      · exact (le_sup_left : _ ≤ small U V D) hm
    | succ n ih =>
      rw [pow_succ]
      apply hd f ((small U V D).comap (d ^ n))
      intro p hp
      apply ih
      intro x
      obtain ⟨i,hi⟩ := ht (p x)
      refine ⟨i, fun y hy => hi (p y) ?_⟩
      rw [hp,pow_succ']
      exact mul_le_mul_of_nonneg_left hy (by norm_num)
  induction z using FreeAddCommGroup.induction_on with
  | zero => exact Eventually.of_forall (fun n => by rw [map_zero]; exact (small _ _ _).zero_mem)
  | neg x hx =>
    filter_upwards [hx] with n hn
    rw [map_neg]; exact (small _ _ _).neg_mem hn
  | add x y hx hy =>
    filter_upwards [hx,hy] with n hn hm
    rw [map_add]; exact (small _ _ _).add_mem hn hm
  | of f =>
    have op (i : Bool) : IsOpen (f ⁻¹' W i) := by
      cases i
      · exact hV.preimage f.continuous
      · exact hU.preimage f.continuous
    have cov : (univ : Set D) ⊆ ⋃ i, f ⁻¹' W i := by
      intro x _
      have h' : f x ∈ U ∪ V := by rw [h]; trivial
      rcases h' with a|a
      · exact mem_iUnion.mpr ⟨true,a⟩
      · exact mem_iUnion.mpr ⟨false,a⟩
    obtain ⟨δ,hδ,hsub⟩ := lebesgue_number_lemma_of_metric isCompact_univ op cov
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1:ℝ)/2) (by norm_num) (by norm_num)
    filter_upwards [ht.eventually (gt_mem_nhds hδ)] with n hn
    apply aux
    intro x
    obtain ⟨i,hi⟩ := hsub x (mem_univ x)
    exact ⟨i, fun _ hy => hi (Metric.mem_ball.mpr (lt_of_le_of_lt hy hn))⟩

end

theorem shrinks₂ : Shrinks (X := X) d₂ := by
  intro f R h
  change d₂ (of f) ∈ R
  rw [d₂,lift_apply_of]
  refine R.add_mem (R.sub_mem (R.add_mem (h _ ?_) (h _ ?_)) (h _ ?_)) (h _ ?_)
  all_goals
    intro s t
    rw [twoDist,twoDist]
    simp only [dL0L1,dH0L1,dH1L0,dH0H1,ContinuousMap.coe_mk,halfLo,halfHi,
      mul_max_of_nonneg _ _ (show (0:ℝ) ≤ 1/2 by norm_num)]
    <;> ac_rfl

theorem shrinks₃ : Shrinks (X := X) d₃ := by
  intro f R h
  change d₃ (of f) ∈ R
  rw [d₃,lift_apply_of]
  repeat' first | apply R.add_mem | apply R.sub_mem | apply h
  all_goals
    intro s t
    rw [threeDist,threeDist]
    simp only [dL0L1L2,dH0L1L2,dH1L0L2,dH2L0L1,dH0H1L2,dH0H2L1,dH1H2L0,dH0H1H2,
      ContinuousMap.coe_mk,halfLo,halfHi,mul_max_of_nonneg _ _ (show (0:ℝ) ≤ 1/2 by norm_num)]
    <;> ac_rfl
theorem d₁_nat (p : C(X,Y)) (c : C₁ X) : d₁ (push₁ p c) = push₁ p (d₁ c) := by
  have h := hom₁ (push₁ p c)
  rw [h₁_nat,natural₂,hom₁,map_sub] at h
  exact sub_left_inj.mp h.symm

theorem preserve {U V : Set X} {D E : Type} [TopologicalSpace D] [TopologicalSpace E]
    (F : ∀ {A : Type} [TopologicalSpace A], FreeAddCommGroup C(D,A) →+ FreeAddCommGroup C(E,A))
    (nat : ∀ {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (p : C(A,B)) c,
      F (FreeAddCommGroup.map (fun w => p.comp w) c) =
        FreeAddCommGroup.map (fun w => p.comp w) (F c))
    {c} (h : c ∈ small U V D) : F c ∈ small U V E := by
  obtain ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,rfl⟩ := AddSubgroup.mem_sup.mp h
  rw [map_add,nat,nat]
  exact AddSubgroup.mem_sup.mpr ⟨_,⟨F a,rfl⟩,_,⟨F b,rfl⟩,rfl⟩

def end₂ : AddMonoid.End (C₂ X) := d₂
def end₃ : AddMonoid.End (C₃ X) := d₃
theorem splits₂ {U V : Set X} (n : ℕ) (z : C₂ X)
    (h : boundary2 z ∈ small U V I) (hs : ((end₂ (X := X)) ^ n) z ∈ small U V Δ2) :
    ∃ y ∈ small U V Δ2, boundary2 y = boundary2 z := by
  induction n generalizing z with
  | zero => exact ⟨z,by rwa [pow_zero,AddMonoid.End.one_apply] at hs,rfl⟩
  | succ n ih =>
    rw [pow_succ] at hs
    obtain ⟨y,hy,he⟩ := ih (d₂ z)
      (by rw [chain₂]; exact preserve (@d₁) (@d₁_nat) h) hs
    refine ⟨y - h₁ (boundary2 z),(small _ _ _).sub_mem hy
      (preserve (@h₁) (@h₁_nat) h),?_⟩
    rw [map_sub,he,chain₂,hom₁,sub_sub_cancel]

theorem splits₃ {U V : Set X} (n : ℕ) (z : C₃ X)
    (h : boundary3 z ∈ small U V Δ2) (hs : ((end₃ (X := X)) ^ n) z ∈ small U V Δ3) :
    ∃ y ∈ small U V Δ3, boundary3 y = boundary3 z := by
  induction n generalizing z with
  | zero => exact ⟨z,by rwa [pow_zero,AddMonoid.End.one_apply] at hs,rfl⟩
  | succ n ih =>
    rw [pow_succ] at hs
    obtain ⟨y,hy,he⟩ := ih (d₃ z)
      (by rw [chain₃]; exact preserve (@d₂) (@d₂_nat) h) hs
    refine ⟨y - h₂ (boundary3 z),(small _ _ _).sub_mem hy
      (preserve (@h₂) (@h₂_nat) h),?_⟩
    rw [map_sub,he,chain₃,hom₂,zero₂,map_zero,sub_zero,sub_sub_cancel]

theorem split : Split_Stmt := by
  intro X _ U V hU hV h
  constructor
  · intro z hz
    let : CompactSpace Δ2 := isCompact_iff_compactSpace.mp
      (isClosed_le continuous_snd continuous_fst).isCompact
    have b (x y : Δ2) : dist x y ≤ 1 := by rw [twoDist]; exact max_le (bd ..) (bd ..)
    obtain ⟨n,hn⟩ := (tiny U V hU hV h v₀ b d₂ shrinks₂ z).exists
    exact splits₂ n z hz hn
  · intro z hz
    let : CompactSpace Δ3 := isCompact_iff_compactSpace.mp
      ((isClosed_le (continuous_snd.comp continuous_snd) (continuous_fst.comp continuous_snd)).inter
        (isClosed_le (continuous_fst.comp continuous_snd) continuous_fst)).isCompact
    let v : Δ3 := ⟨(0,0,0),le_rfl,le_rfl⟩
    have b (x y : Δ3) : dist x y ≤ 1 := by
      rw [threeDist]; exact max_le (bd ..) (max_le (bd ..) (bd ..))
    obtain ⟨n,hn⟩ := (tiny U V hU hV h v b d₃ shrinks₃ z).exists
    exact splits₃ n z hz hn

end
end Frontier.RudolphSmall
