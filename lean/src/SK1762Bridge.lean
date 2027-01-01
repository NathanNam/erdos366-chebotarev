import SK1761Rms
import SK1575Mass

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


open Erdos366.QuotientTerm Erdos366.Paths
open Global366.GainLink.Packet
open Finset
open scoped BigOperators NumberField NNRat
omit [IsGalois ℚ E]
set_option maxHeartbeats 4000000
set_option maxRecDepth 23000

theorem currentWidth1762 (p : Plan d G) (hc : currentBands d p) (a : Fin p.A)
    (i : Padded d) (D : ℝ) (l : L) :
    omega1558 d p a (.inl i) D l = omega d p a i l := by
  unfold omega1558 both268 omega
  rw [add_comm (nominal268 (now d p (.inl i)) l)]
  rcases i with j|z
  · change share d l * p.width a + (nominal268 (p.old a) l + nominal268 (p.current j) l) / _ = _
    rw [massLeaf1575 d p hc j l]
    rfl
  · simp [now,nominal268,residual267]

theorem frameMeanEq1762 {δ : 𝓞 E} {tag : L → Sector} {v : Sector} {t : Tree L Unit}
    (c : Cell1504 G δ tag v t)
    (hu : ∀ F : c.X → ℝ, (𝔼 z, F (c.back z)) = 𝔼 x, F x) (l : L) :
    (∑ z : c.Y, ∑ b : Fin (batch G), ∑ σ : E →ₐ[ℚ] ℂ,
      ‖σ ((c.leaf.f (c.back z) l).val b : E)‖^2) /
      ((Fintype.card c.Y : ℝ) * batch G * Module.finrank ℚ E) =
        frameMean1761 (toFrame1505 c) l := by
  let : ∀ i, Fintype ↥(c.leaf.L i) := c.leaf.fin
  let : ∀ i, Nonempty ↥(c.leaf.L i) := c.leaf.ne
  have bij : Function.Bijective c.leaf.f := by
    constructor
    · intro x y eq
      apply c.free.1.1
      funext a
      exact eq
    · intro x
      obtain ⟨w,hw⟩ := c.free.1.2 (fun _ => x)
      exact ⟨w,congrFun hw ()⟩
  let X := fun i => ↥(c.leaf.L i)
  let e : c.X ≃ ∀ i, X i := Equiv.ofBijective c.leaf.f bij
  let H : X l → ℝ := fun z => 𝔼 b, 𝔼 σ : E →+* ℂ, ‖σ (z.val b)‖^2
  have eq (z : E) : (∑ σ : E →+* ℂ, ‖σ z‖^2) = (∑ σ : E →ₐ[ℚ] ℂ, ‖σ z‖^2) :=
    Equiv.sum_comp (RingHom.equivRatAlgHom E ℂ) (fun σ => ‖σ z‖^2)
  calc
    _ = 𝔼 z : c.Y, H (c.leaf.f (c.back z) l) := by
      simp only [H,expect_eq_sum_div_card,card_univ,Fintype.card_fin,Embeddings.card,eq,
        ←sum_div,div_div,mul_comm,mul_left_comm]
    _ = 𝔼 z : c.X, H (c.leaf.f z l) := hu (fun z => H (c.leaf.f z l))
    _ = 𝔼 z : (∀ i, X i), H (z l) := Fintype.expect_equiv e _ _ fun _ => rfl
    _ = 𝔼 p : X l × ((j : {j // j ≠ l}) → X j), H p.1 :=
      Fintype.expect_equiv (Equiv.piSplitAt l X) _ _ fun _ => rfl
    _ = 𝔼 z, H z := by rw [← Finset.univ_product_univ, Finset.expect_product]; simp
    _ = _ := by unfold frameMean1761; rw [pack1505]

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)

theorem back1762 (r : Run1530 d sys p₀ pr cap Z C shape current G)
    (hu : ∀ m p, let c := fromFrame1505 (r.F m p);
                 ∀ F : c.X → ℝ, (𝔼 z, F (c.back z)) = 𝔼 x, F x)
    (t : List (Move1493Wide d G cap)) (ht : t.length < G) (j : Fin (G^2)) :
    let q := schedule1530 d sys p₀ pr cap Z C shape current r t j
    ∀ (a : Fin q.p.A) (i : Padded d) (l : L),
      squareMean d q.p a i l =
        frameMean1761 (toFrame1505 (liveCell1552 d sys p₀ pr cap Z C shape current r t j a (.inl i))) l := by
  intro q a i l
  let v := pre1540 d sys p₀ pr cap Z C shape current r t j
  let f := word1509Wide d p₀ t v (a,.inl i)
  let g := frames r.B (letter1518 d ∘ f) r.F r.M
    (toFrame1505 (r.start (reserveIndex1513 d f))) (t.length + 1)
  have h : let c := fromFrame1505 g; ∀ F : c.X → ℝ, (𝔼 z, F (c.back z)) = 𝔼 x, F x := by
    unfold g
    rw [frames,dite_eq_left ht,Erdos366.Paths.inside,dite_eq_left (Nat.lt_succ_self _)]
    exact hu _ _
  exact frameMeanEq1762 (fromFrame1505 g) h l

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.currentWidth1762
#print axioms Erdos366.Skeleton.Neutral.frameMeanEq1762
#print axioms Erdos366.Skeleton.Neutral.back1762
