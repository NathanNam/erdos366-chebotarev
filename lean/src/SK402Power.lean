import SK392End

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
open OAI.NumberTheory.ExtendedRiemannHypothesis
variable {ν μ F X I B : Type} [Field F] [Field B]
    [Finite X] [Nonempty X] [Fintype I] (Y : Trial F μ X) (s : I → Plane)
    (q : I → X → MvPolynomial ν F) (hq : ∀ i x, q i x ∈ intPoly ν F)
set_option maxHeartbeats 5900000

def trial402 (hi : ∀ i x, q i x ∈ intPoly ν F) : Trial F ν X where
  env := Y.env
  tap := Y.tap
  S := I
  idx _ := Fin (Nat.card X)
  site := s
  coeff i k x := (q i x)^k.val
  sep := Y.sep
  unit _ := ⟨⟨0,Nat.card_pos⟩,fun _ => pow_zero _⟩
  integral i k x := pow_mem (hi i x) k.val

variable [Finite ν] (a : Arena F B) (p : PriceAt B) (w : ν → ℝ)

theorem leg402 (i : I) (h : ∀ x, p.av (a.eval w (q i x)) ≤ 1) :
    (trial402 Y s q hq).leg a p w i =
      Leg.power p.lab (fun x => a.eval w (q i x)) := by
  have hg : ((trial402 Y s q hq).leg a p w i).Gen
      (fun k : Fin (Nat.card X) => (fun x => a.eval w (q i x)) ^ k.val) := by
    have he : (fun k : Fin (Nat.card X) => (fun x => a.eval w (q i x)) ^ k.val) =
        (fun k x => a.eval w ((trial402 Y s q hq).coeff i k x)) := by
      funext k x
      change (a.eval w (q i x))^k.val = a.eval w ((q i x)^k.val)
      rw [map_pow]
    rw [he]
    exact Trial.gen_leg _ _ _ _ _
  exact hg.unique (Leg.gen_power_card (L:=p.lab) (f:=fun x => a.eval w (q i x)) h)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.trial402
#print axioms Erdos366.Skeleton.Neutral.leg402
