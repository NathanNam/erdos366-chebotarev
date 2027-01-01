import SK580End
import SK557End
import SK552End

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


open WindowPrice Finset
variable {K X J I : Type} [Field K] {A : Env X} {N : ℕ}
    (P : Mux K A J (Fin 2 × I) N) (r : Fin 2 → Equiv.Perm I)
    (y : Fin N → ℝ) (b : Prop)
set_option maxHeartbeats 2300000
local notation "P₁" => shuffle565 P (turn580 r)
local notation "A[" k "]" => sub521 P k
local notation "M[" k "]" => sub521 P₁ k

theorem costs582 (hw : ∀ i, P.weight (turn580 r i) = P.weight i)
    (hr : ∀ i, Sensor.ratio (P.base (turn580 r i)) = Sensor.ratio (P.base i))
    (k : I) (α : ℝ) :
    (pick506 M[k] y b).2 = (pick506 A[k] y b).2 ∧
      chain507 M[k] y b α = chain507 A[k] y b α := by
  have he (i) : Mux.weight M[k] i = Mux.weight A[k] i := hw (i,k)
  have ht (i) : Sensor.ratio (Mux.base M[k] i) = Sensor.ratio (Mux.base A[k] i) := hr (i,k)
  have hf (i j) : fund484 M[k] i j = fund484 A[k] i j := by
    rw [fund484,fund484,he,ht]
  have hs (i j) : spent484 M[k] i j = spent484 A[k] i j := by
    rw [split484,split484,hf,hf]
  refine ⟨pulse552 _ _ _ b zero_lt_one (fun i => by rw [he,one_mul]) ht, ?_⟩
  simp only [chain507,he,hf,hs]

variable (Q : Mux K A Unit (Fin 2 × I) 1) (a : I) (g : Factor) (n : ℕ)
local notation "D₀" => diagonal555 Q (0,a) g n
local notation "D₁" => shuffle565 D₀ (turn580 r)

theorem scale582 (hw : ∀ i, Q.weight (turn580 r i) = Q.weight i)
    (hr : ∀ i, Sensor.ratio (Q.base i) = Sensor.ratio (Q.base (0,a)))
    (z α : ℝ) (k : I) :
    (pick506 (sub521 D₁ k) (fun _ => z) b).2 =
      (pick506 (sub521 D₀ k) (fun _ => z) b).2 ∧
    chain507 (sub521 D₁ k) (fun _ => z) b α =
      chain507 (sub521 D₀ k) (fun _ => z) b α := by
  apply costs582
  · intro i
    rw [price555,price555,hw]
  · intro i
    rw [ratio555,ratio555,hr (turn580 r i),hr i]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.costs582
#print axioms Erdos366.Skeleton.Neutral.scale582
