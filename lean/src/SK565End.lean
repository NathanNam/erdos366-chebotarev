import SK521End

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


open PowerPrice WindowPrice Gauss
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
variable {K X J D D' : Type} [Field K] {A : Env X} {N : ℕ}
    (P : Mux K A J D N) (e : D' ≃ D) (b : ℝ)
set_option maxHeartbeats 2200000
set_option maxRecDepth 17000
def shuffle565 : Mux K A J D' N where
  off := P.off
  off_pos := P.off_pos
  tap := P.tap
  win i := P.win (e i)
  base i := P.base (e i)
  start i := P.start (e i)
  start_gt i := P.start_gt (e i)
  page i := P.page (e i)
  page_off i := P.page_off (e i)
  top i := P.top (e i)
local notation "L₀" => shuffle565 P e
local notation "ν₀" => Var (P.Assign b) P.Term
local notation "ν₁" => Var (Mux.Assign L₀ b) (Mux.Term L₀)

def assign565 : P.Assign b ≃ Mux.Assign L₀ b :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr
    (Equiv.sigmaCongrLeft (β:=fun i => Fin (N+1) × P.Piece i) e).symm (Equiv.refl _))

def tag565 : Fin (Nat.card (P.Assign b)) ≃ Fin (Nat.card (Mux.Assign L₀ b)) :=
  finCongr (Nat.card_congr (assign565 P e b))

def idx565 : (D → Fin (Nat.card (P.Assign b))) ≃
    (D' → Fin (Nat.card (Mux.Assign L₀ b))) :=
  Equiv.arrowCongr e.symm (tag565 P e b)

def rename565 : ν₁ ≃ ν₀ :=
  Equiv.sumCongr (Equiv.sigmaCongrLeft (β:=P.Term) e)
    (Equiv.prodCongr e (tag565 P e b).symm)

theorem coeff565 {F : Type} [Field F] [CharZero F] [IsAlgClosed F] (ι : K →+* F)
    (i : D') (x : P.Assign b) (t : Mux.Term L₀ i) :
    Mux.coefficient L₀ ι true b i t (assign565 P e b x) =
      P.coefficient ι true b (e i) t x := by
  rcases t with ⟨j,_|u⟩ <;> rfl

theorem index565 (k : D → Fin (Nat.card (P.Assign b))) (i : D') :
    idx565 P e b k i = Fin.cast (Nat.card_congr (assign565 P e b)) (k (e i)) := rfl

theorem zero565 (k : D → Fin (Nat.card (P.Assign b))) [Nonempty X] [Fintype D]
    [Fintype D'] [Fintype J] [Fintype X] (h : ∀ i, k i = 0) :
    ∀ i, idx565 P e b k i = 0 := by
  intro i
  rw [index565,h]
  exact Fin.ext rfl

theorem squared565 (f : (D → Fin (Nat.card (P.Assign b))) → ℂ)
    (g : (D' → Fin (Nat.card (Mux.Assign L₀ b))) → ℂ)
    (h : ∀ k, f k = g (idx565 P e b k)) :
    (∑ᶠ k, ‖f k‖^2) = ∑ᶠ k, ‖g k‖^2 :=
  finsum_eq_of_bijective (idx565 P e b) (idx565 P e b).bijective fun k => by rw [h k]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.shuffle565
#print axioms Erdos366.Skeleton.Neutral.assign565
#print axioms Erdos366.Skeleton.Neutral.tag565
#print axioms Erdos366.Skeleton.Neutral.idx565
#print axioms Erdos366.Skeleton.Neutral.rename565
#print axioms Erdos366.Skeleton.Neutral.coeff565
#print axioms Erdos366.Skeleton.Neutral.index565
#print axioms Erdos366.Skeleton.Neutral.zero565
#print axioms Erdos366.Skeleton.Neutral.squared565
