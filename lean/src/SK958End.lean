import SK957End
import SK952End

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


open Finset Real
variable {N : ℕ} {S C H r₀ r B R : ℝ}
local notation "J₀" => Fin (N+1)
set_option maxHeartbeats 7400000
set_option maxRecDepth 41000

def stripSum958 (S C : ℝ) (l : J₀ → ℝ) (r : ℝ) :=
  ∑ j, strip953 S C (l j) r

theorem point958 (l h D δ p q a : J₀ → ℝ) (hl : StrictMono l)
    (hs : 0 ≤ S) (hc : 0 ≤ C) (h₀ : 0 < r₀) (hr : r₀ ≤ r)
    (hD : ∀ j, S ≤ D j)
    (hp : p 0 ≤ H) (h₁ : ∀ j : Fin N, p j.succ ≤ q j.castSucc)
    (ht : h (Fin.last N) ≤ q (Fin.last N))
    (he : ∀ j, |(p j - q j - (D j*l j+δ j)/r) - (D j - D j*l j/r)| ≤ C)
    (hB : B ≤ C)
    (hb : ∀ j : Fin N, h j.castSucc - a j.succ ≤ S+B)
    (hd : ∀ j : Fin N, R-δ j.succ ≤ (C-B)*r₀)
    (hh : ∀ j : Fin N, h j.castSucc ≤ q j.castSucc+C)
    (hq : ∀ j : Fin N, extra938 (l j.castSucc) (l j.succ) (h j.castSucc)
      (a j.succ) (S*l j.succ+δ j.succ) R r ≤ q j.castSucc) :
    (∑ j, max 0 (p j - q j - (D j*l j+δ j)/r)) -
      baseline952 H h (fun j => D j*l j) r + correction952 l δ r ≤
      2 * stripSum958 S C l r := by
  have hn (j : J₀) : 0 ≤ strip953 S C (l j) r := nonneg953 hc ..
  have hm : 0 ≤ stripSum958 S C l r := sum_nonneg (fun j _ => hn j)
  rw [two_mul]
  refine compare952 H r l h (fun j => D j*l j) δ p q
    (fun j => strip953 S C (l j) r) hl hp h₁ hm ?_
    (fun j => sign953 hc hs (hD j) (h₀.trans_le hr) (he j))
  intro j hj hmax
  cases j using Fin.lastCases with
  | last => exact ht.trans (le_add_of_nonneg_right hm)
  | cast j =>
    have hu : r ≤ l j.succ := by
      by_contra! h
      have h' := hmax _ h
      rw [Fin.le_def,Fin.val_succ,Fin.val_castSucc] at h'
      omega
    exact (recover957 hs hc h₀ hr hj hu (hb j) hB (hd j) (hh j) (hq j)).trans
      (add_le_add le_rfl (single_le_sum (f:=fun i => strip953 S C (l i) r)
        (fun i _ => hn i) (mem_univ j.succ)))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.stripSum958
#print axioms Erdos366.Skeleton.Neutral.point958
