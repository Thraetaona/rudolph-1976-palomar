module

public import Frontier.RudolphTiles8Pair.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000

noncomputable section
open Set Complex Filter Topology
open Frontier.RudolphPhase Frontier.RudolphFlight
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow
open scoped Classical

open Frontier.RudolphSingular
open scoped unitInterval
open Frontier.RudolphTiles8Lift Frontier.RudolphStar8
namespace Frontier.RudolphTiles8Pair

variable {X Y ι : Type} [TopologicalSpace X] [TopologicalSpace Y]


variable {f : C(X,Y)} {U : Set Y} {d e : Tri Y} {p n : ι → Tri X}

theorem separate (h : Faces f d p) {a : Δ2} (ha : regular a) :
    Function.Injective fun i => p i a := by
  intro i j e
  exact (h.2 _ ha _ (h.1 j a)).unique e rfl

variable [CompactSpace X] [T2Space X] [T2Space Y]

theorem sheets (fin : ∀ y, (f ⁻¹' {y}).Finite) (cov : IsCoveringMapOn f U)
    (openD : ∀ t, regular t → d t ∈ U) {a : Δ2} (ha : regular a)
    (b : ι → X) (ib : Function.Injective b) (fb : ∀ i, f (b i) = d a)
    (sur : ∀ x, f x = d a → ∃ i, b i = x) (w : X ≃ₜ X)
    (fw : ∀ x, f (w x) = f x) (u : Equiv.Perm ι) (wb : ∀ i, w (b i) = b (u i)) :
    ∃ p : ι → Tri X, Faces f d p ∧ (∀ i, p i a = b i) ∧
      ∀ i, (⟨w,w.continuous⟩ : C(X,X)).comp (p i) = p (u i) := by
  have lifting := triangleLift fin cov d openD
  choose p hp using fun i => (lifting a ha (b i) (fb i)).exists
  refine ⟨p,⟨fun i => (hp i).2,?_⟩,fun i => (hp i).1,?_⟩
  · intro t ht x hx
    obtain ⟨g,hg,uniq⟩ := lifting t ht x hx
    obtain ⟨i,hi⟩ := sur _ (hg.2 a)
    have eq : p i = g := (lifting a ha _ (fb i)).unique (hp i) ⟨hi.symm,hg.2⟩
    refine ⟨i,(ContinuousMap.congr_fun eq t).trans hg.1,?_⟩
    intro j hj
    have je : p j = g := uniq _ ⟨hj,(hp j).2⟩
    apply ib
    rw [← (hp i).1,← (hp j).1,eq,je]
  intro i
  apply (lifting a ha _ (fb (u i))).unique _ (hp (u i))
  exact ⟨(congrArg w (hp i).1).trans (wb i),fun t => (fw _).trans ((hp i).2 t)⟩

def mid : I := ⟨1/2,by norm_num⟩
def j₁ (t : I) : Δ2 := ⟨(t,0),bot_le⟩
def j₂ (t : I) : Δ2 := ⟨(1,t),le_top⟩
def j₃ (t : I) : Δ2 := ⟨(t,t),le_rfl⟩
def along (j : I → Δ2) := ∀ t : I, 0 < (t:ℝ) → (t:ℝ) < 1 → regular (j t)

theorem axes : along j₁ ∧ along j₂ ∧ along j₃ := by
  simp only [along,regular,j₁,j₂,j₃,show ((0:I):ℝ) = 0 from rfl,show ((1:I):ℝ) = 1 from rfl]
  exact ⟨fun t a b => ⟨a,by norm_num,by linarith⟩,fun t a b => ⟨by norm_num,b,by linarith⟩,
    fun t a b => ⟨a,b,by linarith⟩⟩

theorem atMid {j : I → Δ2} (h : along j) : regular (j mid) :=
  h mid (by norm_num [mid]) (by norm_num [mid])

theorem seam (fin : ∀ y, (f ⁻¹' {y}).Finite) (cov : IsCoveringMapOn f U)
    (openD : ∀ t, regular t → d t ∈ U) (hp : Faces f d p) (hn : Faces f e n)
    (j : I → Δ2) (hj : along j) (cj : Continuous j) (eq : ∀ t, e (j t) = d (j t))
    {i k : ι} (hit : n i (j mid) = p k (j mid)) :
    ∀ t, n i (j t) = p k (j t) := by
  let J : C(I,Δ2) := ⟨j,cj⟩
  have h := edgeLift fin cov (d.comp J) (fun t a b => openD _ (hj t a b))
    mid (by norm_num [mid]) (by norm_num [mid]) _ (hp.1 k (j mid))
  have g : (n i).comp J = (p k).comp J :=
    h.unique ⟨hit,fun t => (hn.1 i _).trans (eq t)⟩ ⟨rfl,fun _ => hp.1 _ _⟩
  exact ContinuousMap.congr_fun g

theorem slot [Finite ι] (fin : ∀ y, (f ⁻¹' {y}).Finite) (cov : IsCoveringMapOn f U)
    (openD : ∀ t, regular t → d t ∈ U) (hp : Faces f d p) (hn : Faces f e n)
    (w : X ≃ₜ X) (u : Equiv.Perm ι)
    (wp : ∀ i, (⟨w,w.continuous⟩ : C(X,X)).comp (p i) = p (u i))
    (wn : ∀ i, (⟨w,w.continuous⟩ : C(X,X)).comp (n i) = n (u i))
    (j : I → Δ2) (hj : along j) (cj : Continuous j) (eq : ∀ t, e (j t) = d (j t)) :
    ∃ A : Equiv.Perm ι, Commute A u ∧ ∀ i t, n i (j t) = p (A i) (j t) := by
  have h := atMid hj
  choose a ha using fun i => (hp.2 _ h _ ((hn.1 i _).trans (eq mid))).exists
  have inj : Function.Injective a := by
    intro i k e
    apply separate hn h
    change n i (j mid) = n k (j mid)
    rw [← ha i,← ha k,e]
  let A := Equiv.ofBijective a ⟨inj,Finite.surjective_of_injective inj⟩
  refine ⟨A,?_,fun i => seam fin cov openD hp hn j hj cj eq (ha i).symm⟩
  apply Equiv.ext
  intro i
  apply separate hp h
  change p (a (u i)) (j mid) = p (u (a i)) (j mid)
  rw [ha,← wp,← wn]
  exact congrArg w (ha i).symm

theorem pair : Pair_Stmt := by
  intro X Y _ _ _ _ _ f U fin cov d e hd he e₁ e₂ e₃ w fw
  let a := j₁ mid
  have ha : regular a := atMid axes.1
  have eq : e a = d a := ContinuousMap.congr_fun e₁ mid
  let ι := ↥(f ⁻¹' {d a})
  let _ : Fintype ι := (fin _).fintype
  let b : ι → X := Subtype.val
  have ib : Function.Injective b := Subtype.val_injective
  have hb (i : ι) : f (b i) = d a := i.property
  let r : ι → ι := fun i => ⟨w (b i),(fw _).trans (hb i)⟩
  have ir : Function.Injective r :=
    fun _ _ h => ib (w.injective (congrArg b h))
  let u := Equiv.ofBijective r ⟨ir,Finite.surjective_of_injective ir⟩
  obtain ⟨p,hp,ap,wp⟩ := sheets fin cov hd ha b ib hb (fun x hx => ⟨⟨x,hx⟩,rfl⟩)
    w fw u (fun _ => rfl)
  obtain ⟨n,hn,an,wn⟩ := sheets fin cov he ha b ib (fun i => (hb i).trans eq.symm)
    (fun x hx => ⟨⟨x,hx.trans eq⟩,rfl⟩) w fw u (fun _ => rfl)
  obtain ⟨A,hA,sa⟩ := slot fin cov hd hp hn w u wp wn j₂ axes.2.1
    (by unfold j₂;fun_prop) (ContinuousMap.congr_fun e₂)
  obtain ⟨C,hC,sc⟩ := slot fin cov hd hp hn w u wp wn j₃ axes.2.2
    (by unfold j₃;fun_prop) (ContinuousMap.congr_fun e₃)
  refine ⟨ι,inferInstance,A⁻¹,A*C⁻¹,u⁻¹,p,n,hp,hn,?_,hA.inv_inv,
    (hA.mul_left hC.inv_left).inv_right,wp,wn⟩
  intro i
  refine ⟨ContinuousMap.ext (seam fin cov hd hp hn j₁ axes.1
    (by unfold j₁;fun_prop) (ContinuousMap.congr_fun e₁) ((an i).trans (ap i).symm)),
    ContinuousMap.ext (sa i),?_⟩
  rw [inv_mul_cancel_left]
  exact ContinuousMap.ext (sc i)

end Frontier.RudolphTiles8Pair
end
