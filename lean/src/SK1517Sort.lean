import SK1509End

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


open Erdos366.RegisterGate Erdos366.CommonCuts Erdos366.GroupOrder
open Erdos366.UniformStep (width)
open Erdos366.SingleRuns Erdos366.Paths
open Global366.GainLink.Packet
open Real
set_option maxHeartbeats 2800000

theorem partition1517 {α β : Type} (k : α → β) (x : α → ℝ)
    (J : List β) (nd : J.Nodup) (all : ∀ i, i ∈ J) (r : List α) (nodup : r.Nodup) :
    ∃ f : β → List α, (J.flatMap f).Perm r ∧
      (∀ b a, a ∈ f b ↔ a ∈ r ∧ k a = b) ∧
      ∀ b, (f b).Nodup ∧ (f b).Pairwise (fun a c => x a ≤ x c) := by
  let R := fun a c => x a ≤ x c
  let : Std.Total R := ⟨fun a b => le_total (x a) (x b)⟩
  let : IsTrans α R := ⟨fun _ _ _ => le_trans⟩
  let g := fun b => r.filter (fun a => decide (k a = b))
  let f := fun b => List.insertionSort R (g b)
  have p (b : β) : (f b).Perm (g b) := List.perm_insertionSort R _
  have m (b : β) (a : α) : a ∈ f b ↔ a ∈ r ∧ k a = b := by
    rw [(p b).mem_iff]
    simp [g]
  have h (b : β) : (f b).Nodup := (p b).nodup_iff.mpr (nodup.filter _)
  refine ⟨f,?_,m,fun b => ⟨h b,List.pairwise_insertionSort R _⟩⟩
  have d₀ : (J.flatMap f).Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun i _ => h i,nd.imp ?_⟩
    intro i j neq z hi hj
    exact neq (((m i z).mp hi).2.symm.trans ((m j z).mp hj).2)
  apply (List.perm_ext_iff_of_nodup d₀ nodup).mpr
  intro a
  rw [List.mem_flatMap]
  exact ⟨fun ⟨b,_,h₀⟩ => ((m b a).mp h₀).1,
    fun ha => ⟨k a,all _,(m _ _).mpr ⟨ha,rfl⟩⟩⟩

theorem apart1517 {α : Type} (f w : α → ℝ) (r : List α) (v : ℝ)
    (base : ∀ i ∈ r, v ≤ f i) (nd : r.Nodup)
    (ord : r.Pairwise (fun i j => f i ≤ f j))
    (gap : ∀ i ∈ r, ∀ j ∈ r, i ≠ j → f i ≤ f j → f i + w i ≤ f j) :
    Apart f w v r := by
  induction r generalizing v with
  | nil => exact True.intro
  | cons a r ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp nd
    obtain ⟨le,tail⟩ := List.pairwise_cons.mp ord
    refine ⟨base a List.mem_cons_self,ih _ ?_ ht tail ?_⟩
    · intro j hj
      exact gap a List.mem_cons_self j (List.mem_cons_of_mem _ hj)
        (fun h => ha (h.symm ▸ hj)) (le _ hj)
    · intro i hi j hj
      exact gap i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.partition1517
#print axioms Erdos366.Skeleton.Neutral.apart1517
