module

public import Frontier.RudolphDual4Tails.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Frontier.RudolphDual4Tails
open Frontier.RudolphSingular Frontier.RudolphPageH1 Frontier.RudolphStokes
  Frontier.RudolphFlux Frontier.RudolphCyclicRank Frontier.RudolphStep
noncomputable section
variable {k X D : Type} [Field k] [TopologicalSpace X] [TopologicalSpace D]

open Frontier.RudolphDual4Shift

theorem primitive : Primitive_Stmt := by
  intro k X _ _ t group fin f hs hc
  let p : Tri X → (ℤ →₀ k) := fun a => Finsupp.ofSupportFinite _ (hs a)
  have hp (u : Tet X) : p (f0 u) - p (f1 u) + p (f2 u) - p (f3 u) = 0 := by
    ext n
    exact hc ((t n).comp u)
  obtain ⟨F,g,hg⟩ := RudolphPairRank.transfer (k := k) (i := ContinuousMap.id X)
    (r := ContinuousMap.id X) (fun _ => rfl) p hp
  let B := Module.finBasis k (H2 k X)
  obtain ⟨n,hn⟩ := (Set.finite_iUnion fun i => (F (B i)).support.finite_toSet).exists_notMem
  let z : (ℤ →₀ k) →ₗ[k] k := Finsupp.lapply n
  have hz : z ∈ LinearMap.ker F.dualMap := by
    rw [LinearMap.mem_ker]
    apply B.ext
    intro i
    change F (B i) n = 0
    by_contra ne
    exact hn (Set.mem_iUnion.mpr ⟨i,Finsupp.mem_support_iff.mpr ne⟩)
  refine ⟨fun e => z (g ((t (-n)).comp e)),funext fun a => ?_⟩
  have eq := hg ⟨z,hz⟩ ((t (-n)).comp a)
  have e : (t n).comp ((t (-n)).comp a) = a := by
    ext1 x
    change t n (t (-n) (a x)) = _
    rw [group.add,add_neg_cancel,group.zero]
  exact (congrArg f e.symm).trans eq

variable {t : ℤ → C(X,X)} {h : X → ℝ}

/-- An arbitrarily supported primitive can be replaced by one vanishing
at the negative end of every individual orbit. -/
theorem oneEnd (A : Shifts t) (f : Tri X → k) (hs : Short t f)
    {g : Edge X → k} (hg : f = dg g) :
    ∃ q : Edge X → k, f = dg q ∧
      ∀ e, ∃ b : ℤ, ∀ n < b, q ((t n).comp e) = 0 := by
  obtain ⟨P,fix,small⟩ := project k
  let q := fun e => P (fun i => g ((t i).comp e))
  refine ⟨q,funext fun a => ?_,?_⟩
  · have eq : (fun i => f ((t i).comp a)) =
        (fun i => g ((t i).comp (e01 a))) + (fun i => g ((t i).comp (e12 a))) -
        (fun i => g ((t i).comp (e02 a))) := by rw [hg]; rfl
    have ha : (t 0).comp a = a := ContinuousMap.ext fun _ => A.zero _
    exact (congrArg f ha.symm).trans <| (fix _ (hs a).bddBelow).symm.trans (by
      rw [eq,map_sub,map_add]; rfl)
  intro e
  obtain ⟨b,hb⟩ := small (fun i => g ((t i).comp e))
  refine ⟨b,fun n hn => ?_⟩
  have eq : (fun i => g ((t i).comp ((t n).comp e))) = fun i => g ((t (i+n)).comp e) :=
    funext fun i => congrArg g (ContinuousMap.ext fun x => A.add _ _ _)
  unfold q
  rw [eq]
  exact hb n hn

theorem otherEnd (A : Shifts t) (f : Tri X → k) (hs : Short t f)
    {g : Edge X → k} (hg : f = dg g) :
    ∃ q : Edge X → k, f = dg q ∧
      ∀ e, ∃ b : ℤ, ∀ n > b, q ((t n).comp e) = 0 := by
  let s := fun i : ℤ => t (-i)
  have B : Shifts s := ⟨by simp [s,A.zero],by
    intro i j x
    simp only [s,A.add,neg_add]⟩
  have sf : Short s f := fun a =>
    (hs a).preimage (f := fun n => -n) neg_injective.injOn
  obtain ⟨q,eq,d⟩ := oneEnd B f sf hg
  refine ⟨q,eq,fun e => ?_⟩
  obtain ⟨b,hb⟩ := d e
  refine ⟨-b,fun n hn => ?_⟩
  simpa only [s,neg_neg] using hb (-n) (by omega)

theorem support (H : Level t h) (q : Edge X → k)
    (lo : ∀ e, ∃ b : ℤ, ∀ n < b, step k h (t n (e 0)) = 1 →
      step k h (t n (e 1)) = 1 → q ((t n).comp e) = 0)
    (hi : ∀ e, ∃ b : ℤ, ∀ n > b, step k h (t n (e 0)) = 0 →
      step k h (t n (e 1)) = 0 → q ((t n).comp e) = 0) : Short t q := by
  intro e
  obtain ⟨a,ha⟩ := lo e
  obtain ⟨b,hb⟩ := hi e
  let l := min ⌊h (e 0)⌋ ⌊h (e 1)⌋
  let u := max ⌊h (e 0)⌋ ⌊h (e 1)⌋
  apply (Set.finite_Icc (min a l) (max b u)).subset
  intro i ne
  have low (x : X) (hl : i ≤ ⌊h x⌋) : step k h (t i x) = 1 := by
    rw [step,H,ite_eq_left (sub_nonneg.mpr (Int.le_floor.mp hl))]
  have high (x : X) (hh : ⌊h x⌋ < i) : step k h (t i x) = 0 := by
    rw [step,H,ite_eq_right (fun e => hh.not_ge (Int.le_floor.mpr (sub_nonneg.mp e)))]
  simp only [l,u]
  constructor
  · by_contra! lt
    simp only [lt_min_iff] at lt
    exact ne (ha i lt.1 (low _ lt.2.1.le) (low _ lt.2.2.le))
  · by_contra! lt
    simp only [max_lt_iff] at lt
    exact ne (hb i lt.1 (high _ lt.2.1) (high _ lt.2.2))

def cut (h : X → ℝ) (z : closed k X) (e : Edge X) : k := step k h (e 0) * z.val e

theorem cut_eq (h : X → ℝ) (z : closed k X) : dg (cut h z) = jump h z.val := by
  funext a
  change step k h (e01 a 0) * z.val (e01 a) + step k h (e01 a 1) * z.val (e12 a) -
    step k h (e01 a 0) * z.val (e02 a) = _
  rw [← z.property a,jump]
  ring

theorem split : Jump_Stmt := by
  intro k X _ _ t h A H fin f hs hc
  obtain ⟨g,hg⟩ := primitive A fin f hs hc
  obtain ⟨l,hl,lo⟩ := oneEnd A f hs hg
  obtain ⟨u,hu,hi⟩ := otherEnd A f hs hg
  let z : closed k X := ⟨u-l,by
    intro a
    have e := congrFun (hu.symm.trans hl) a
    simp only [dg] at e
    simp only [Pi.sub_apply]
    linear_combination e⟩
  refine ⟨z,u - cut h z,support H _ ?_ ?_,?_⟩
  · intro e
    obtain ⟨b,hb⟩ := lo e
    refine ⟨b,fun i lt one _ => ?_⟩
    simp only [Pi.sub_apply,cut,ContinuousMap.comp_apply,one,one_mul,z,hb i lt,sub_zero,sub_self]
  · intro e
    obtain ⟨b,hb⟩ := hi e
    refine ⟨b,fun i gt zero _ => ?_⟩
    simp only [Pi.sub_apply,cut,ContinuousMap.comp_apply,zero,zero_mul,hb i gt,sub_zero]
  rw [hu,← cut_eq]
  funext a
  simp only [dg,Pi.sub_apply,Pi.add_apply]
  abel

theorem exactJump : Exact_Stmt := by
  intro k X _ _ t h H z hz
  obtain ⟨u,hu⟩ := hz
  let v := fun x => step k h x * u x
  let q := fun e : Edge X => cut h z e - (v (e 1) - v (e 0))
  refine ⟨q,support H _ ?_ ?_,?_⟩
  · intro e
    refine ⟨0,fun i _ one two => ?_⟩
    simp only [q,cut,v,hu,ContinuousMap.comp_apply,one,two,one_mul,sub_self]
  · intro e
    refine ⟨0,fun i _ one two => ?_⟩
    simp only [q,cut,v,hu,ContinuousMap.comp_apply,one,two,zero_mul,sub_self]
  rw [← cut_eq]
  funext a
  change dg (cut h z) a = (cut h z (e01 a) - (v (e01 a 1) - v (e01 a 0))) +
    (cut h z (e12 a) - (v (e12 a 1) - v (e01 a 1))) -
    (cut h z (e02 a) - (v (e12 a 1) - v (e01 a 0)))
  rw [dg]
  abel

end
end Frontier.RudolphDual4Tails
