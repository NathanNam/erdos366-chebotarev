import SK1168Calm
import SK1159Cold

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


open Gauss Finset
attribute [local instance] Cone.costs
set_option maxHeartbeats 3500000
set_option maxRecDepth 78000
variable {K A : Type} [Field K] [NumberField K] [Field A] {e : K →+* A}
  {S₀ : Gauss.System e} (Z : Zoom S₀) (v : FinPlace K)

theorem losses1183 (hs : S₀.Valid)
    {D : ℕ → Type} [∀ n, Fintype (D n)]
    {ν X : ∀ n, D n → Type} [∀ n i, Finite (ν n i)]
    [∀ n i, Finite (X n i)] [∀ n i, Nonempty (X n i)]
    (T : ∀ n i, Trial A (ν n i) (X n i)) (w : ∀ n i, ν n i → ℝ)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ j in Z.U, ∀ i,
      S₀.coldPrice (T (Z.b j) i) (w (Z.b j) i) <
        (T (Z.b j) i).price S₀.arena (S₀.lab (Z.cold v j)) (w (Z.b j) i) + ε := by
  let f : ∀ n, D n → ∀ t, S₀.Ω v t → ℝ :=
    fun n i _ s => S₀.loss (T n i) (w n i) s
  have h := simultaneous1168 Z v f (fun _ _ _ _ ht => hs.bdd _ _ _ ht)
    (fun _ _ _ _ ht => hs.nonneg _ _ ht)
    (fun n _ i => hs.mean_tendsto (T n i) v (fun _ => w n i) tendsto_id)
  filter_upwards [h.eventually (gt_mem_nhds he)] with j hj i
  rw [← sub_lt_iff_lt_add']
  exact lt_of_le_of_lt (single_le_sum (f:=fun i => f (Z.b j) i (Z.t j) (Z.cold v j))
    (fun i _ => hs.nonneg _ _ (Z.t_pos j) _) (mem_univ i)) hj


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.losses1183
