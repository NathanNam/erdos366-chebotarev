import SK290Wire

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


open Gauss PowerPrice Finset
open scoped BigOperators
variable {X D K J B F : Type} [Field K] [Field B] [Field F]
    {A : Env X} {N : ℕ} (P : WindowPrice.Mux K A J D N) (b : ℝ)
local notation "ν" => Var (P.Assign b) P.Term
set_option maxHeartbeats 9000000

def pulse290 (s : D) : Fin (N+1) ↪ ν :=
  ⟨fun j => .inl ⟨s,j,none⟩,by intro i j h; simpa using h⟩

def prefix290 (s : D) (j : Fin (N+1)) : Finset ν :=
  (Finset.Iic j).map (pulse290 P b s)

/-- In the new coordinates a live term contains exactly the edges.
The corresponding noise term contains the same edges and its own noise. -/
def route290 : ν → Finset ν
  | .inl ⟨s,j,none⟩ => prefix290 P b s j
  | .inl ⟨s,j,some l⟩ => insert (.inl ⟨s,j,some l⟩) (prefix290 P b s j)
  | .inr k => {.inr k}

theorem absent290 (s : D) (j : Fin (N+1)) (l : P.Piece s) :
    (Sum.inl ⟨s,j,some l⟩ : ν) ∉ prefix290 P b s j := by
  intro h
  obtain ⟨i,_,hi⟩ := mem_map.mp h
  change (Sum.inl ⟨s,i,none⟩ : ν) = Sum.inl ⟨s,j,some l⟩ at hi
  simp at hi

def back290 (y : ν → B) : ν → B
  | .inl ⟨s,j,none⟩ =>
    y (pulse290 P b s j) / Fin.cases (motive := fun _ => B) 1
      (fun i => y (pulse290 P b s i.castSucc)) j
  | .inl ⟨s,j,some l⟩ => y (.inl ⟨s,j,some l⟩) / y (pulse290 P b s j)
  | .inr k => y (.inr k)

theorem product290 (y : ν → B) (hy : ∀ i, y i ≠ 0) (s : D) (j : Fin (N+1)) :
    (∏ i ∈ prefix290 P b s j, back290 P b y i) = y (pulse290 P b s j) := by
  rw [prefix290,prod_map]
  induction j using Fin.induction with
  | zero =>
    have hz : Finset.Iic (0 : Fin (N+1)) = {0} := by
      ext i
      rw [mem_Iic,mem_singleton,Fin.ext_iff]
      change i.val ≤ 0 ↔ i.val = 0
      omega
    rw [hz,prod_singleton]
    exact div_one _
  | succ j ih =>
    have hn : j.succ ∉ Finset.Iic j.castSucc := by
      rw [mem_Iic]
      exact Nat.not_succ_le_self j.val
    rw [rangeStep287,prod_insert hn,ih]
    exact div_mul_cancel₀ _ (hy _)

theorem right290 (y : ν → B) (hy : ∀ i, y i ≠ 0) :
    send290 (route290 P b) (back290 P b y) = y := by
  funext i
  rcases i with ⟨s,j,_|l⟩|k
  · exact product290 P b y hy s j
  · rw [send290,route290,prod_insert (absent290 P b s j l),product290 P b y hy]
    exact div_mul_cancel₀ _ (hy _)
  · rw [send290,route290,prod_singleton]
    rfl


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pulse290
#print axioms Erdos366.Skeleton.Neutral.prefix290
#print axioms Erdos366.Skeleton.Neutral.route290
#print axioms Erdos366.Skeleton.Neutral.absent290
#print axioms Erdos366.Skeleton.Neutral.back290
#print axioms Erdos366.Skeleton.Neutral.product290
#print axioms Erdos366.Skeleton.Neutral.right290
