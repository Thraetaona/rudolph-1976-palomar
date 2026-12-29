module

public import Frontier.RudolphXPage.Statements
public import Frontier.RudolphReduction.Proofs
public import Frontier.RudolphWinding.Proofs
public import Mathlib.LinearAlgebra.Matrix.Diagonal

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphXPage
open Frontier.RudolphTowers Frontier.RudolphWeights Frontier.RudolphReduction
  Frontier.RudolphWinding Module

theorem contraction : Cups_Stmt := by
  intro n K E _ _ _ D ω r lag x
  constructor
  · rintro h _ ⟨v,rfl⟩
    rw [← lag]
    rintro _ ⟨u,rfl⟩
    exact congrFun (congrFun h u) v
  · intro h
    funext u v
    have e : weight D x (r v) ∈ ω.orthogonal (LinearMap.range r) :=
      lag.symm ▸ h _ ⟨v,rfl⟩
    exact e (r u) ⟨u,rfl⟩

variable {n : ℕ} {K X : Type} [Field K] [AddCommGroup X] [Module K X]
  {D : Forest n} {ω : LinearMap.BilinForm K (Space D K)} {r : X →ₗ[K] Space D K}
  {ρ : ℕ → K} {rev : Equiv.Perm (Ix D)} {σ : K ≃+* K}

private lemma multipliers (h : Page D ω r ρ rev σ)
    (lag : ω.orthogonal (LinearMap.range r) = LinearMap.range r) :
    Multipliers D (cups D ω r) := by
  have iffC := contraction D ω r lag
  constructor
  · apply (iffC _).mpr
    intro v hv
    have e : weight D (1 : Fin n → K) v = v := funext fun _ => one_mul _
    exact e.symm ▸ hv
  · intro x y hx hy
    apply (iffC _).mpr
    intro v hv
    have e : weight D (x*y) v = weight D x (weight D y v) :=
      funext fun _ => mul_assoc _ _ _
    rw [e]
    exact (iffC x).mp hx _ ((iffC y).mp hy _ hv)
  · intro i j
    simp only [iffC, h.blocks]

private def mask (D : Forest n) (K : Type) [Field K] (i : Fin n) (a : ℕ) (b : Ix D) : K :=
  if D.block b.1 = D.block i ∧ b.2.val = a then 1 else 0

private lemma dimension (D : Forest n) (K : Type) [Field K] (i : Fin n) (a : ℕ) :
    finrank K (LinearMap.range (LinearMap.mul K _ (mask D K i a))) = (D.fiber i a).card := by
  classical
  let m := mask D K i a
  have mat : LinearMap.mul K _ m = (Matrix.diagonal m).mulVecLin := by
    rw [Matrix.mulVecLin_diagonal]
    rfl
  change finrank K (LinearMap.range (LinearMap.mul K _ m)) = _
  rw [mat,Module.finrank,← LinearMap.rank,LinearMap.rank_diagonal,Cardinal.toNat_natCast,
    Fintype.card_subtype]
  have sel (b : Ix D) : b ∈ Finset.univ.filter (fun j => m j ≠ 0) ↔
      D.block b.1 = D.block i ∧ b.2.val = a := by simp [m,mask]
  apply Finset.card_bij (fun b _ => b.1)
  · intro b hb
    obtain ⟨eq,e⟩ := (sel b).mp hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq,e ▸ b.2.property⟩
  · rintro ⟨b,u⟩ hb ⟨c,v⟩ hc (e : b = c)
    subst c
    have h : u = v := Subtype.ext (((sel _).mp hb).2.trans ((sel _).mp hc).2.symm)
    rw [h]
  · intro b hb
    obtain ⟨eq,mem⟩ := (Finset.mem_filter.mp hb).2
    exact ⟨⟨b,⟨a,mem⟩⟩,(sel _).mpr ⟨eq,rfl⟩,rfl⟩

private lemma select_name (h : Page D ω r ρ rev σ) (i : Fin n) (a : ℕ)
    (ha : a ∈ D.atoms i) (v : Space D K) (hv : v ∈ LinearMap.range r) :
    (fun b : Ix D => if b.2.val = a then v b else 0) ∈ LinearMap.range r := by
  classical
  let t : Ix D := ⟨i,⟨a,ha⟩⟩
  have filter (s : Finset (Ix D)) : ∃ u ∈ LinearMap.range r,
      (∀ b : Ix D, b.2.val = a → u b = v b) ∧ ∀ b ∈ s, b.2.val ≠ a → u b = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨v,hv,fun _ _ => rfl,by simp⟩
    | @insert j s _ ih =>
      obtain ⟨u,hu,on,off⟩ := ih
      by_cases hj : j.2.val = a
      · refine ⟨u,hu,on,?_⟩
        intro b hb ne
        rcases Finset.mem_insert.mp hb with rfl|hb
        · contradiction
        exact off b hb ne
      have nz : ρ a - ρ j.2.val ≠ 0 :=
        sub_ne_zero.mpr fun e => hj (h.names j t e.symm)
      let w := (ρ a - ρ j.2.val)⁻¹ • (time D ρ u - ρ j.2.val • u)
      have formula (b : Ix D) :
          w b = (ρ a - ρ j.2.val)⁻¹ * ((ρ b.2.val - ρ j.2.val)*u b) := by
        rw [sub_mul]
        rfl
      refine ⟨w,Submodule.smul_mem _ _ (Submodule.sub_mem _ (h.stable _ hu)
        (Submodule.smul_mem _ _ hu)),?_,?_⟩
      · intro b eq
        rw [formula,eq,← mul_assoc,inv_mul_cancel₀ nz,one_mul,on b eq]
      · intro b hb ne
        rw [formula]
        rcases Finset.mem_insert.mp hb with rfl|hb
        · rw [sub_self,zero_mul,mul_zero]
        rw [off b hb ne,mul_zero,mul_zero]
  obtain ⟨u,hu,on,off⟩ := filter Finset.univ
  have eq : (fun b : Ix D => if b.2.val = a then v b else 0) = u := by
    funext b
    split
    · exact (on b ‹_›).symm
    exact (off b (Finset.mem_univ _) ‹_›).symm
  rw [eq]
  exact hu

private lemma support (h : Page D ω r ρ rev σ) (b c : Ix D) (x y : K)
    (hn : ω (Pi.single b x) (Pi.single c y) ≠ 0) :
    b.1 = c.1 ∧ (rev b).2.val = c.2.val := by
  let u : Space D K := Pi.single b x
  let v : Space D K := Pi.single c y
  have diag (k : Ix D → K) (j : Ix D) (z : K) :
      LinearMap.mul K _ k (Pi.single j z) = k j • Pi.single j z := by
    funext w
    by_cases hw : w=j
    · subst w
      rfl
    simp [hw]
  have he (f : Fin n → K) : f b.1 = f c.1 := by
    have H := h.split f u v
    unfold weight u v at H
    rw [diag,diag,map_smul,LinearMap.smul_apply,map_smul] at H
    exact mul_right_cancel₀ hn H
  have same : b.1 = c.1 := by
    by_contra ne
    have z := he (Pi.single b.1 1)
    simp [Ne.symm ne] at z
  have prod : ρ b.2.val * ρ c.2.val = 1 := by
    have H := h.symplectic u v
    unfold time u v at H
    rw [diag,diag,map_smul ω,LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,
      ← mul_assoc] at H
    exact mul_right_cancel₀ hn (H.trans (one_mul _).symm)
  have nz : ρ b.2.val ≠ 0 := left_ne_zero_of_mul_eq_one prod
  exact ⟨same,h.names _ _ (mul_left_cancel₀ nz ((h.reciprocal b).trans prod.symm))⟩

private lemma adj (h : Page D ω r ρ rev σ) (i : Fin n) (a : ℕ) :
    ∀ u v, ω (LinearMap.mul K _ (mask D K i a ∘ rev) u) v =
      ω u (LinearMap.mul K _ (mask D K i a) v) := by
  let e := LinearMap.mul K _ (mask D K i a ∘ rev)
  let f := LinearMap.mul K _ (mask D K i a)
  have eqn : LinearMap.comp ω e = LinearMap.compl₂ ω f := by
    apply LinearMap.pi_ext
    intro b x
    apply LinearMap.pi_ext
    intro c y
    change ω (e (Pi.single b x)) (Pi.single c y) = ω (Pi.single b x) (f (Pi.single c y))
    have diag (k : Ix D → K) (j : Ix D) (z : K) :
        LinearMap.mul K _ k (Pi.single j z) = k j • Pi.single j z := by
      funext w
      by_cases hw : w=j
      · subst w
        rfl
      simp [hw]
    unfold e f
    rw [diag,diag,map_smul,LinearMap.smul_apply,map_smul]
    by_cases hz : ω (Pi.single b x) (Pi.single c y) = 0
    · rw [hz,smul_zero,smul_zero]
    obtain ⟨hb,hc⟩ := support h b c x y hz
    simp only [Function.comp_apply,mask,h.inside,hb,hc]
  exact fun u v => DFunLike.congr_fun (DFunLike.congr_fun eqn u) v

theorem geometry : Geometry_Stmt := by
  intro n K E Y _ _ _ _ _ _ D ω r pair δ ρ rev σ dual h
  have lag := boundary ω pair r δ dual
  have m := multipliers h lag
  have sp : Spectrum D ω (LinearMap.range r) (rev.arrowCongr σ.toEquiv) := by
    intro i a ha
    refine ⟨_,_,⟨adj h i a,?_,?_,h.fixed,?_⟩,dimension D K i a⟩
    · intro v
      funext b
      change mask D K i a b * (mask D K i a b * v b) = mask D K i a b * v b
      unfold mask
      split <;> simp
    · intro v hv
      let x : Fin n → K := fun j => if D.block j = D.block i then 1 else 0
      have zero : cups D ω r x = 0 := by
        apply (interpolate D _ m x).mpr
        intro b c eqn
        simp only [x,eqn]
      have pr := (contraction D ω r lag x).mp zero v hv
      have hq := select_name h i a ha _ pr
      convert hq using 1
      funext b
      simp only [mask,LinearMap.mul_apply',Pi.mul_apply,weight,x]
      by_cases eq : D.block b.1 = D.block i <;> by_cases ea : b.2.val = a <;> simp [eq,ea]
    · intro u
      funext b
      simp only [Equiv.arrowCongr_apply,Function.comp_apply,LinearMap.mul_apply',Pi.mul_apply,
        Equiv.apply_symm_apply,RingEquiv.toEquiv_eq_coe]
      change σ (mask D K i a b * u (rev.symm b)) =
        mask D K i a b * σ (u (rev.symm b))
      simp [mask,apply_ite σ]
  exact ⟨m,sp,parity D ω _ _ h.nd lag sp⟩

end Frontier.RudolphXPage
