module

public import Frontier.Portfolio08Obstruction.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000

noncomputable section
namespace Frontier.Portfolio08Obstruction
open Canon Frontier.Review07LensCobordism Frontier.Review02Levine
open Frontier.Portfolio02Characters Frontier.Portfolio07Link Frontier.Portfolio08Link
open Frontier.Portfolio08Extension Frontier.Portfolio08Kernel FurtherTheory.CassonGordonTau

variable {H X : Type} [AddCommGroup H] [TopologicalSpace X]

lemma marks (e : (ℤ × Four H) ≃+ H₁ (B X)) : Marks (torsion e) := by
  refine ⟨fun _ _ h => congrArg Prod.snd (e.injective h),?_⟩
  intro n hn x hx
  obtain ⟨⟨z,v⟩,rfl⟩ := e.surjective x
  rw [← map_nsmul] at hx
  have hz : n • z = 0 := congrArg Prod.fst (e.injective (hx.trans (map_zero e).symm))
  have eq : z = 0 := (smul_eq_zero.mp hz).resolve_left hn.ne'
  exact ⟨v,congrArg e (Prod.ext eq.symm rfl)⟩

theorem restrictions : Restrictions_Stmt := by
  intro X _ _ _ hX H _ _ e t ht m φ
  let j := (induced (inc X)).comp (torsion e)
  constructor
  · rintro ⟨k,ψ,-,hp⟩ v hv
    apply fraction_injective (3^m)
    rw [← hp 0 v,map_zero,show induced (inc X) (e (0,v)) = 0 from hv,map_zero,map_zero]
  intro hk
  let χ : Four H →+ ZMod (3^m) := AddMonoidHom.mk' (fun v => ∑ r, φ r (v r)) (by
    intro a b; simp [Finset.sum_add_distrib])
  have : AddGroup.FG (H₁ X) := generation X 4 hX
  obtain ⟨k,ψ,hm,hμ,hv⟩ := Portfolio08Extension.primary _ _ j t _ ht m χ hk
  refine ⟨k,ψ,hm,fun z v => ?_⟩
  have hs : (z,v) = z • ((1,0) : ℤ × Four H) + (0,v) := by ext <;> simp
  rw [hs,map_add,map_add,map_add,map_zsmul,map_zsmul,map_zsmul,hμ,smul_zero,zero_add]
  exact hv v

private def axis (r : Fin 4) : H →+ Four H :=
  AddMonoidHom.mk' (fun x => Pi.single r x) (by intro a b; rw [Pi.single_add])

lemma splitForm (b : Four H →+ Four H →+ QZ) (hb : Blocks b)
    (hs : ∀ x y, b x y = b y x) (hi : Function.Injective b) :
    ∃ l : H →+ H →+ QZ, b = full l ∧
      (∀ x y, l x y = l y x) ∧ (∀ x, (∀ y, l x y = 0) → x = 0) := by
  let a : H →+ Four H := axis 0
  let l : H →+ H →+ QZ := AddMonoidHom.mk' (fun x => (b (a x)).comp a) (by
    intro x y; rw [map_add,map_add,AddMonoidHom.add_comp])
  have hsum (x : Four H) : (∑ r, axis r (x r)) = x := by
    funext s
    simp [Finset.sum_apply,axis,Pi.single_apply]
  have form (r : Fin 4) (x : H) (y : Four H) : b (axis r x) y = l x (y r) := by
    calc
      _ = b (axis r x) (∑ s, axis s (y s)) := congrArg (b _) (hsum y).symm
      _ = _ := by
        rw [map_sum]
        change (∑ s, b (Pi.single r x) (Pi.single s (y s))) = b (Pi.single 0 x) (Pi.single 0 (y r))
        simp only [hb r,Finset.sum_ite_eq, Finset.mem_univ,ite_true]
  refine ⟨l,?_, fun x y => hs (a x) (a y),?_⟩
  · apply AddMonoidHom.ext
    intro x
    apply AddMonoidHom.ext
    intro y
    calc
      _ = b (∑ r, axis r (x r)) y := congrArg (fun z => b z y) (hsum x).symm
      _ = _ := by
        rw [hs,map_sum]
        exact Finset.sum_congr rfl fun r _ => (hs _ _).trans (form r (x r) y)
  · intro x hx
    have eq : axis 0 x = 0 := hi (by
      rw [map_zero]
      exact AddMonoidHom.ext fun y => (form 0 x y).trans (hx _))
    simpa [axis] using congrFun eq 0

theorem obstruction : Obstruction_Stmt := by
  refine ⟨twist.2,?_⟩
  intro V hv X _ _ _ _ _ hX hQ u hu H _ _ hn e t ht blocks
  obtain ⟨ν,b,hν,he,hb,hbi,hbs,hm⟩ := filling X hX hQ u hu _ _ (marks e)
  obtain ⟨l, rfl,hs,hd⟩ := splitForm b (blocks ν hν he b hb) hbs hbi.1
  refine ⟨ν,l,hν,he,hb,hs,hd,hm,?_,?_⟩
  · obtain ⟨k,I,Y,fi,fy,hk,ni,ny,x,χ,s,hr,hk',hp⟩ := fullGroup V hv H hn l hs hd _ hm
    exact ⟨k,I,Y,fi,fy,hk,ni,ny,x,χ,s,hr,
      fun i => (restrictions X hX H e t ht _ _).mpr (hk' i),hp⟩
  · intro c hc f hf
    obtain ⟨φ,hφ,hnz⟩ := detect V hv H hn l hs hd _ hm c hc f hf
    exact ⟨φ,(restrictions X hX H e t ht _ _).mpr hφ,hnz⟩

end Frontier.Portfolio08Obstruction
