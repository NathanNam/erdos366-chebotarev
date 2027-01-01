import SK1492Data
import SK213MCenters
import SK597End
import SK878End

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


open Finset WindowPrice
open scoped BigOperators
set_option maxHeartbeats 5200000
set_option maxRecDepth 28000

variable (p : Plan d G) (i : ↥d.positiveMass) (l : L)
local notation "U₀" => fiber596 d p i l
local notation "β₀" => interval877 d p i l
local notation "g₀" => gal877 d p i l

omit [IsGalois ℚ E] in
theorem currentVariance1492 (a : Fin p.A) :
    (𝔼 b : Fin (batch G), variance1470 (sample592 d p l (a,i,b))) ≤
      rmsCap d p a i l ^ 2 := by
  unfold variance1470
  rw [expect_comm]
  refine le_trans ?_ (rms244 d p a i l 1)
  refine expect_le_expect fun φ _ => expect_le_expect fun k _ => ?_
  refine (centerMoment213 (fun x => φ (sample592 d p l (a,i,k) x))).trans_eq ?_
  exact expect_pi_eval (X:=fun u : Fin p.A × Current d => (p.pkt u.1 (onX d u.2)).Ω)
    (a,.inl (.inl i)) (fun r => ‖φ (sample244 d p a i l k r)‖^2)

omit [IsGalois ℚ E] in
theorem argument1492 (a : Fin p.A) (b : Fin (batch G)) (g : Gal(E/ℚ))
    (x : Assign d p (onX d)) :
    arg1492 (win592 d p l (g,a,i,b)) x = g (sample592 d p l (a,i,b) x) ∧
    IsIntegral ℤ (arg1492 (win592 d p l (g,a,i,b)) x) := by
  have h : ((win592 d p l (g,a,i,b)).d : E) = 1 := rfl
  simp only [arg1492,h,div_one]
  exact ⟨read592 d p l g (a,i,b) x, RingOfIntegers.isIntegral_coe _⟩

omit [IsGalois ℚ E] in
def currentPack1492 (a : Fin p.A) (hs : currentSeparated d p) (hne : (U₀).Nonempty)
    (T : ℝ) : Pack1492 E (Calibration.first d p).env where
  n := Fintype.card ↥U₀
  pos := by rw [Fintype.card_coe]; exact Finset.card_pos.mpr hne
  d := batch G
  hd := Nat.cast_pos.mp (batch_pos G)
  g := g₀ ∘ (Fintype.equivFin ↥U₀).symm
  B := β₀ ∘ (Fintype.equivFin ↥U₀).symm
  disjoint := fun _ _ h => separate877 d p i l hs _ _
    ((Fintype.equivFin ↥U₀).symm.injective.ne h)
  w := fun b j => win592 d p l (g₀ ((Fintype.equivFin ↥U₀).symm j),a,i,b)
  h := fun _ _ => T
  sector := fun _ => p.tag l
  mass := (p.tag l).mass
  same := fun _ => rfl
  f := fun b => sample592 d p l (a,i,b)
  full := fun b _ => ⟨⟨rfl,fun x => (argument1492 d p i l a b _ x).2⟩,rfl⟩
  conjugate := fun b _ x => (argument1492 d p i l a b _ x).1
  Y := rmsCap d p a i l
  nonneg := le_trans (Real.sqrt_nonneg _) (le_max_right _ _)
  bound := by
    let I₀ := (inferInstance : Fintype (Assign d p (onX d)))
    have h (I : Fintype (Assign d p (onX d))) :
        (𝔼 b, @variance1470 E (Assign d p (onX d)) _ _ I (sample592 d p l (a,i,b))) ≤
          rmsCap d p a i l ^ 2 := by
      rw [Subsingleton.elim I I₀]
      exact currentVariance1492 d p i l a
    exact h (Calibration.first d p).assignments

omit [IsGalois ℚ E] in
theorem currentTest1492 (a : Fin p.A) (hs : currentSeparated d p) (hne : (U₀).Nonempty)
    (T : ℝ) : (currentPack1492 d p i l a hs hne T).test = part596 d p a i l T := by
  rw [part877,Pack1492.test,Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  exact Equiv.sum_comp (Fintype.equivFin ↥U₀).symm (fun j =>
    Test.win (win592 d p l (g₀ j,a,i,b)) (β₀ j) T)

theorem currentFee1492 (a : Fin p.A) (hs : currentSeparated d p) (hne : (U₀).Nonempty)
    (T : ℝ) : (currentPack1492 d p i l a hs hne T).fee p.κ₀ = currentCharge d p a i l := by
  let e := (Fintype.equivFin ↥U₀).symm
  let J := fun j => endpoints837 p.κ₀ (β₀ j)
  obtain ⟨hw,ha⟩ := erase1490 g₀ e.toEmbedding J
    (fun j h => (h (e.surjective j)).elim)
  change mass843 β₀ p.κ₀ = mass843 (β₀ ∘ e) p.κ₀ at hw
  change arch1473 g₀ β₀ p.κ₀ = arch1473 (g₀ ∘ e) (β₀ ∘ e) p.κ₀ at ha
  change (p.tag l).mass * (batch G : ℝ) * (arch1473 (g₀ ∘ e) (β₀ ∘ e) p.κ₀ +
    mass843 (β₀ ∘ e) p.κ₀ / 2 * explicit1486 (Fintype.card ↥U₀) (rmsCap d p a i l)) = _
  rw [← hw,← ha,Fintype.card_coe,explicit1486,Nat.cast_sub (show 1 ≤ (U₀).card from
    Finset.card_pos.mpr hne),Nat.cast_one]
  simpa only [Real.sq_sqrt (show 0 ≤ 1 + (rmsCap d p a i l)^2 by positivity), arch1473] using
    fee878 d p i l a hne

theorem currentPacks1492 (hs : currentSeparated d p) (T : ℝ) :
    ∃ (U : Type) (_ : Fintype U) (q : U → Pack1492 E (Calibration.first d p).env),
      (∑ u, (q u).test) = currentOnly d p T ∧
      (∑ u, (q u).fee p.κ₀) = ∑ a, ∑ k, ∑ m, currentCharge d p a k m := by
  refine ⟨rows597 d p, inferInstance, fun z =>
    currentPack1492 d p z.2.1 z.2.2.val z.1 hs
      ((support596 d p z.2.1 z.2.2.val).mp z.2.2.property) T, ?_, ?_⟩
  · simp only [currentOnly, own596, rows597, cells597, Fintype.sum_prod_type, Fintype.sum_sigma,
      currentTest1492]
  · simp only [rows597, cells597, Fintype.sum_prod_type, Fintype.sum_sigma, currentFee1492]
    exact sum_congr rfl fun a _ => sum_congr rfl fun k _ => (current596 d p a k).symm

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.currentVariance1492
#print axioms Erdos366.Skeleton.Neutral.argument1492
#print axioms Erdos366.Skeleton.Neutral.currentPack1492
#print axioms Erdos366.Skeleton.Neutral.currentTest1492
#print axioms Erdos366.Skeleton.Neutral.currentFee1492
#print axioms Erdos366.Skeleton.Neutral.currentPacks1492
