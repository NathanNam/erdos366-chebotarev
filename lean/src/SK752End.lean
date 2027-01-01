import SK744End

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


open Finset Erdos366.A6 WindowPrice Sensor
variable {D J X K : Type} [LinearOrder D] [Field K] {A : Env X} {N : ℕ}
    (P : Mux K A J D N)
set_option maxHeartbeats 1900000
set_option maxRecDepth 14000

omit [LinearOrder D] in
theorem decline752 (hc : ∀ i k, ratio (P.base i) = ratio (P.base k))
    (hs : ∀ i k, (P.win i).cut.I = (P.win k).cut.I)
    {i k : D} (h : (P.base i).lo < (P.base k).lo) (n : ℕ) :
    P.weight k * ratio (P.base k)^n < P.weight i * ratio (P.base i)^n := by
  rw [hc i k]
  apply mul_lt_mul_of_pos_right _ (pow_pos (ratio_pos _) n)
  rw [Mux.weight,Mux.weight,hs i k]
  exact div_lt_div_of_pos_left (P.win k).cut.I.mass_pos (P.base i).pos h

theorem orders752 (s : Fin N → Bands D) (a : Fin N → ℝ)
    (hc : ∀ i k, ratio (P.base i) = ratio (P.base k))
    (hs : ∀ i k, (P.win i).cut.I = (P.win k).cut.I)
    (ha : ∀ j, 0 < a j)
    (hp : ∀ (j : Fin N) i, P.weight i * ratio (P.base i)^j.val = a j * (s j).p i)
    (hq : ∀ (j : Fin N) i, P.weight i * ratio (P.base i)^(j.val+1) = a j * (s j).q i) :
    (∀ j i k, (P.base i).lo < (P.base k).lo → (s j).p k < (s j).p i) ∧
    (∀ j i k, (P.base i).lo < (P.base k).lo → (s j).q k < (s j).q i) := by
  constructor
  · intro j i k h
    rw [← mul_lt_mul_iff_right₀ (ha j),← hp,← hp]
    exact decline752 P hc hs h j.val
  intro j i k h
  rw [← mul_lt_mul_iff_right₀ (ha j),← hq,← hq]
  exact decline752 P hc hs h (j.val+1)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.decline752
#print axioms Erdos366.Skeleton.Neutral.orders752
