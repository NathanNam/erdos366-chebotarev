import SK962End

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


open Real Sensor Profile Finset
variable {D : Type} [Fintype D] {N : ℕ}
variable (l δ : Fin (N+1) → D → ℝ) (h : Fin N → D → ℝ)
  (a T : Fin (N+1) → ℝ) {R r₀ H r B S : ℝ}
set_option maxHeartbeats 7200000
set_option maxRecDepth 36000


theorem active963
    (hr : 0 < R) (h₀ : 0 < r₀) (he : r₀ ≤ r) (hh : 0 ≤ H)
    (ha : ∀ j, 0 ≤ a j) (hm : ∀ k i, h k i ≤ a k.castSucc + B)
    (hB : R * Fintype.card D / r₀ ≤ B)
    (hc : ∀ k, |before961 a H k - a k - T k| ≤ B)
    (hs : ∀ k i, |δ k i| ≤ B*r₀)
    (hR : R ≤ B*r₀) (hS : 0 ≤ S) (hT : ∀ k, S ≤ T k)
    (hstep : ∀ k : Fin N, T k.succ = S)
    (horder : ∀ i, StrictMono fun k => l k i) (i : D) :
    (∑ k, max 0 (target949 l a R r₀ H k i r -
      lower949 l (coeff962 l δ T) h a R r₀ k i r - (T k*l k i + δ k i)/r)) -
      baseline952 H (fun k => height961 h a k i) (fun k => T k*l k i) r +
      correction952 (fun k => l k i) (fun k => δ k i) r ≤
      2 * stripSum958 S (4*B) (fun k => l k i) r := by
  have hb : 0 ≤ B := le_trans (by positivity) hB
  refine point958 (R:=R) (B:=2*B) (fun k => l k i) (fun k => height961 h a k i)
    T (fun k => δ k i) (fun k => target949 l a R r₀ H k i r)
    (fun k => lower949 l (coeff962 l δ T) h a R r₀ k i r) a (horder i)
    hS (by positivity) h₀ he hT ?_ ?_ ?_
    (fun j => offset962 l δ h a T hr h₀ he hh ha hm hB hc hs j i)
    (by linarith only [hb]) ?_ ?_ ?_ ?_
  · rw [target949,Fin.cases_zero,rise,ite_eq_left (show r ∈ Set.Ici r₀ from he),
      max_eq_right hh]
  · intro j
    rw [target949,Fin.cases_succ,lower949,Fin.lastCases_castSucc,supplied939]
    exact le_max_left ..
  · rw [height961,Fin.lastCases_last,lower949,Fin.lastCases_last,rise,
      ite_eq_left (show r ∈ Set.Ici r₀ from he)]
    exact le_max_right ..
  · intro j
    rw [height961,Fin.lastCases_castSucc]
    have hg := (abs_le.mp (hc j.succ)).2
    rw [before961,Fin.cases_succ,hstep] at hg
    linarith only [hg,hm j i]
  · intro j
    linarith only [hR,(abs_le.mp (hs j.succ i)).1]
  · intro j
    rw [height961,Fin.lastCases_castSucc]
    have hg := (sandwich961 l (coeff962 l δ T) h a hr h₀ he hh ha hm hB j.castSucc i).2.1
    linarith only [hb,hg,hm j i]
  intro j
  rw [height961,Fin.lastCases_castSucc,lower949,Fin.lastCases_castSucc,supplied939,
    coeff962,hstep]
  exact le_max_right ..

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.active963
