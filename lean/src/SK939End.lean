import SK937End
import SK938End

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


open Real Profile Asymptotic ScaledModel ProbeCalculus.World
variable {K D : Type} [Field K] [NumberField K] {v : FinPlace K} [Fintype D]
    {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
    {c : Cut} {a R r₀ b : ℝ} (l u h w : D → ℝ)
set_option maxHeartbeats 7600000
set_option maxRecDepth 36000

def supplied939 (R r₀ a b : ℝ) (k : D) (r : ℝ) :=
  max (low936 u R r₀ a k r) (extra938 (l k) (u k) (h k) b (w k) R r)

theorem radial939 (hr : 0 < R) (h₀ : 0 < r₀) (ha : 0 ≤ a) (hl : ∀ i, r₀ ≤ l i)
    (k : D) : Radial 0 (supplied939 l u h w R r₀ a b k) :=
  (radial936 u hr h₀ ha k).sup (radial938 (h₀.trans_le (hl k)))

theorem both939 [WindowLaws L] (hi : Function.Injective u) (hr : 0 < R)
    (h₀ : 0 < r₀) (ha : 0 ≤ a) (hl : ∀ i, r₀ ≤ l i)
    (hp : ∀ i, R < w i)
    (hw : ∀ i j, u i < u j → w i + R * ((Fintype.card D : ℝ) + 1) ≤ w j)
    (M : L.I → Matrix D D L.B)
    (hm : ∀ᶠ m in L.u, ∀ k i,
      (L.lab m).av (M m k i) ≤ exp (-(safe936 w R k i/L.b m)))
    (G : D → ℝ → ℝ) (hg : ∀ i, Radial 0 (G i))
    (hb : ∀ i r, r₀ ≤ r → b ≤ G i r)
    (ht : ∀ i r, 0 < r → low936 u R r₀ a i r - w i/r ≤ G i r)
    (y : D → W.Val L.R) (hy : ∀ i, W.Has (L.view c .id 0 (G i)) (y i)) :
    ∀ k, W.Has (L.view c .id 0 (supplied939 l u h w R r₀ a b k)) (transmit937 M y k) := by
  intro k
  refine row935 (radial939 l u h w hr h₀ ha hl k) hg
    (fun i m => M m k i) (safe936 w R k) (positive936 w hp hr k)
    (hm.mono fun _ h' => h' k) ?_ y hy
  intro i r hpos
  have hs : w k - R ≤ safe936 w R k i := by
    unfold safe936
    split
    · subst k
      exact sub_le_self _ hr.le
    exact sub_le_sub_right (le_max_left ..) _
  rw [supplied939,← max_sub_sub_right]
  exact max_le ((pull936 u w hi hr hw hp k i r hpos).trans
    (max_le ((hg i).le hpos) (ht i r hpos)))
    (input938 hpos (positive936 w hp hr k i) hs ((hg i).le hpos)
      (fun e => hb i r ((hl k).trans e)))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.supplied939
#print axioms Erdos366.Skeleton.Neutral.radial939
#print axioms Erdos366.Skeleton.Neutral.both939
