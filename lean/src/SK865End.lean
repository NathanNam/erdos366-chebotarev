import SK859End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Finset Erdos366.Register
set_option maxHeartbeats 4300000
set_option maxRecDepth 27000

theorem one865 : Continuous rawOne := by
  unfold rawOne
  fun_prop

theorem between865 : Continuous (fun z : (ℝ × ℝ) × (ℝ × ℝ) => rawBetween z.1 z.2) := by
  unfold rawBetween
  fun_prop

variable {D C R : Type} {l : Filter R} {I : D → Band} {J : R → D → Band}
    (hl : ∀ i, Tendsto (fun x => (J x i).lo) l (𝓝 (I i).lo))
    (hh : ∀ i, Tendsto (fun x => (J x i).hi) l (𝓝 (I i).hi)) (κ : ℝ)
include hl hh

theorem ends865 (i : D) :
    Tendsto (fun x => endpoints837 κ (J x i)) l (𝓝 (endpoints837 κ (I i))) :=
  ((tendsto_const_nhds (x:=κ)).div (hh i) (I i).hi_pos.ne').prodMk_nhds ((tendsto_const_nhds (x:=κ)).div (hl i) (I i).pos.ne')

theorem signed865 (N : D → Prop) (i : D) :
    Tendsto (fun x => oriented843 (J x) N κ i) l (𝓝 (oriented843 I N κ i)) := by
  unfold oriented843
  by_cases e : N i
  · simp only [ite_eq_left e]
    exact ((tendsto_const_nhds (x:=κ)).div (hl i) (I i).pos.ne').neg.prodMk_nhds
      ((tendsto_const_nhds (x:=κ)).div (hh i) (I i).hi_pos.ne').neg
  simp only [ite_eq_right e]
  exact ends865 hl hh κ i

variable [Fintype D]

theorem fee865 (N : D → Prop) :
    Tendsto (fun x => fee843 (J x) N κ) l (𝓝 (fee843 I N κ)) := by
  have h₁ (i : D) : Tendsto (fun x => rawOne (endpoints837 κ (J x i))) l
      (𝓝 (rawOne (endpoints837 κ (I i)))) :=
    one865.continuousAt.tendsto.comp (ends865 hl hh κ i)
  have h₂ (i j : D) : Tendsto (fun x => if i = j then 0 else
      rawBetween (oriented843 (J x) N κ i) (oriented843 (J x) N κ j)) l
      (𝓝 (if i = j then 0 else rawBetween (oriented843 I N κ i) (oriented843 I N κ j))) := by
    by_cases e : i = j
    · simp only [ite_eq_left e]
      exact tendsto_const_nhds
    simp only [ite_eq_right e]
    exact between865.continuousAt.tendsto.comp
      ((signed865 hl hh κ N i).prodMk_nhds (signed865 hl hh κ N j))
  exact ((tendsto_finsetSum univ (fun i _ => h₁ i)).sub
    ((tendsto_finsetSum univ (fun i _ => tendsto_finsetSum univ
      (fun j _ => h₂ i j))).div_const 2)).div_const 2

theorem group865 [Fintype C] [DecidableEq C] (u : D → C) (N : D → Prop) :
    Tendsto (fun x => fiberFee859 (J x) κ u N) l (𝓝 (fiberFee859 I κ u N)) := by
  unfold fiberFee859
  exact tendsto_finsetSum univ fun i _ => fee865
    (I:=fun j : {t : D // u t = i} => I j.val) (J:=fun x j => J x j.val)
    (fun j => hl j.val) (fun j => hh j.val) κ (fun j => N j.val)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.one865
#print axioms Erdos366.Skeleton.Neutral.between865
#print axioms Erdos366.Skeleton.Neutral.ends865
#print axioms Erdos366.Skeleton.Neutral.signed865
#print axioms Erdos366.Skeleton.Neutral.fee865
#print axioms Erdos366.Skeleton.Neutral.group865
