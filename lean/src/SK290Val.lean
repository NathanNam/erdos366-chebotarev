import SK290Path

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

/-- The live variables carry consecutive differences. The remaining
noise weight is measured relative to the signal in its slot. -/
def levels290 (w : ν → ℝ) : ν → ℝ
  | .inl ⟨s,j,none⟩ => w (pulse290 P b s j) -
      Fin.cases (motive := fun _ => ℝ) 0 (fun i => w (pulse290 P b s i.castSucc)) j
  | .inl ⟨s,j,some l⟩ => w (.inl ⟨s,j,some l⟩) - w (pulse290 P b s j)
  | .inr k => w (.inr k)

theorem backSize290 (p : PriceAt B) (w : ν → ℝ) (y : ν → B)
    (hy : ∀ i, p.av (y i) = Real.exp (-w i)) (i : ν) :
    p.av (back290 P b y i) = Real.exp (-levels290 P b w i) := by
  rcases i with ⟨s,j,_|l⟩|k
  · cases j using Fin.cases with
    | zero => simpa only [back290,levels290,Fin.cases_zero,div_one,sub_zero] using (hy (pulse290 P b s 0))
    | succ j =>
      rw [back290,levels290,Fin.cases_succ,Fin.cases_succ,map_div₀,hy,hy,← Real.exp_sub]
      congr 1
      ring
  · rw [back290,levels290,map_div₀,hy,hy,← Real.exp_sub]
    congr 1
    ring
  · exact hy _

variable [Finite D]

theorem both290 {a : Arena F B} {p : PriceAt B} (ha : a.Generic p) (w : ν → ℝ) :
    (∀ i, p.av (send290 (route290 P b) (a.x (levels290 P b w)) i) = Real.exp (-w i)) ∧
      ∃ z : ν → B, (∀ j, p.av (z j) = Real.exp (-levels290 P b w j)) ∧
        send290 (route290 P b) z = a.x w := by
  have hn (i : ν) : a.x w i ≠ 0 := by
    intro h
    have h' := ha.av_x w i
    rw [h,map_zero] at h'
    exact (Real.exp_pos _).ne h'
  have hs := backSize290 P b p w _ (ha.av_x w)
  have hr := right290 P b (a.x w) hn
  refine ⟨fun i => ?_,_,hs,hr⟩
  refine Eq.trans ?_ (ha.av_x w i)
  conv_rhs => rw [← hr]
  simp only [send290,map_prod,ha.av_x,hs]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.levels290
#print axioms Erdos366.Skeleton.Neutral.backSize290
#print axioms Erdos366.Skeleton.Neutral.both290
