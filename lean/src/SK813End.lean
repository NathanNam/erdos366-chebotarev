import SK752End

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


open Sensor WindowPrice
set_option maxHeartbeats 2400000
set_option maxRecDepth 19000

theorem between813 {B C : Band} {j N : ℕ} (hj : j ≤ N)
    (h₀ : B.lo < C.lo) (hN : (bandAt B N).lo < (bandAt C N).lo) :
    (bandAt B j).lo < (bandAt C j).lo := by
  rcases le_total (ratio B) (ratio C) with h|h
  · have hshift (A : Band) : (bandAt A j).lo = (bandAt A N).lo * ratio A^(N-j) := by
      have hp := ratio_pos A
      have he : ratio A^N = ratio A^j * ratio A^(N-j) := by rw [← pow_add,Nat.add_sub_of_le hj]
      rw [bandAt_lo,bandAt_lo,he]
      field_simp
    rw [hshift B,hshift C]
    exact (mul_lt_mul_of_pos_right hN (pow_pos (ratio_pos B) _)).trans_le
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ratio_pos B).le h _) (bandAt C N).pos.le)
  rw [bandAt_lo,bandAt_lo]
  exact lt_of_lt_of_le ((div_lt_div_iff_of_pos_right (pow_pos (ratio_pos B) j)).mpr h₀)
    (div_le_div_of_nonneg_left C.pos.le (pow_pos (ratio_pos C) _) (pow_le_pow_left₀ (ratio_pos _).le h _))

variable {D J X K : Type} [Field K] {A : Env X} {N : ℕ} (P : Mux K A J D N)

def terminal813 : Prop := ∀ i k, (P.base i).lo < (P.base k).lo →
   (bandAt (P.base i) N).lo < (bandAt (P.base k) N).lo

theorem uniform813 (hc : ∀ i k, ratio (P.base i) = ratio (P.base k)) : terminal813 P := by
  intro i k hik
  rw [bandAt_lo,bandAt_lo,hc i k,div_lt_div_iff_of_pos_right (pow_pos (ratio_pos _) _)]
  exact hik

theorem lower813 (j : ℕ) (i : D) :
    P.weight i * ratio (P.base i)^j = (P.win i).cut.I.mass / (bandAt (P.base i) j).lo := by
  rw [Mux.weight,bandAt_lo]
  have h₁ := (P.base i).pos
  have h₂ := ratio_pos (P.base i)
  field_simp

theorem decline813 (ho : terminal813 P) (hs : ∀ i k, (P.win i).cut.I = (P.win k).cut.I)
    {i k : D} (hik : (P.base i).lo < (P.base k).lo) {j : ℕ} (hj : j ≤ N) :
    P.weight k * ratio (P.base k)^j < P.weight i * ratio (P.base i)^j := by
  rw [lower813,lower813,hs i k]
  exact div_lt_div_of_pos_left (P.win k).cut.I.mass_pos (bandAt _ _).pos
    (between813 hj hik (ho i k hik))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.between813
#print axioms Erdos366.Skeleton.Neutral.terminal813
#print axioms Erdos366.Skeleton.Neutral.uniform813
#print axioms Erdos366.Skeleton.Neutral.lower813
#print axioms Erdos366.Skeleton.Neutral.decline813
