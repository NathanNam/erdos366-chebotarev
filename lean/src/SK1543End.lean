import SK1543Endpoint
import SK1543Sweep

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


open scoped BigOperators
open Global366.GainLink.Packet
set_option maxHeartbeats 7200000
set_option maxRecDepth 22000
variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  {cap W₀ : ℝ} (t : List (Move1493Wide d G cap)) (a : Array1497Wide d p₀ t W₀)
  (i : Move1493Wide d G cap)

omit [IsGalois ℚ E] in
theorem terminal1543 (hg : 0 < G) (hp : 0 < cap) {W R e : ℝ}
    (hW : 0 ≤ W) (hR : 0 ≤ R) :
    let u := fun z : Fin a.p.A × Fin (Count d) => a.p.floor z.1 + i.h z.2
    let b := (𝔼 z, u z) - radius203 G cap
    let lo : Fin a.p.A × Fin (Count d) → ℝ := fun _ => b
    let q := asFactors1497Wide d p₀ pr t a
    (∀ k : Fin (G^40),
      let l := k.val+1
      let w := tariff1493 d a.p p₀ i.M (q.width l)
      let f := value228 (XZ d a.p) sys pr l i.M (debit228 d a.p id sys pr l)
      let F := linear203 w 0
      (∀ z, w z ≤ W) ∧
      (∀ j c, pieceNet228 d a.p sys pr l b j c ≤
        b * chargeWidth228 d a.p pr l (reserveDepth d p₀ G) j c + e) ∧
      f (u ⊔ lo) - f lo ≤ F (u ⊔ lo) - F lo +
        ((Count d:ℝ)*R) * (𝔼 z, ((u ⊔ lo) z - lo z)) + (Count d:ℝ)*e) →
    score1493 d sys p₀ pr q i.M i.h ≤ budget203 G cap W ((Count d:ℝ)*R) ((Count d:ℝ)*e) := by
  intro u b lo q h
  let : Nonempty (Alphabet d) := ⟨reserveCol187 d⟩
  let : Nonempty (Fin (Count d)) := ⟨firstIdx187 d⟩
  let : Nonempty (Fin a.p.A) := ⟨⟨0,a.p.many⟩⟩
  let : Nonempty (Fin (XZ d a.p).A) := ⟨⟨0,a.p.many⟩⟩
  obtain ⟨K,fK,v,o,hk,hv,hu⟩ := expand1497 hg a.word (reserveOrder187 d)
    ((G:ℝ)^6) cap (levels1497Wide d t) i.h (levelsRange1497Wide d t hp) i.range
  have hu' (z : Fin a.p.A × Fin (Count d)) :
      u z = (G:ℝ)^6 + ∑ j, v j (o z j) :=
    (congrArg (· + i.h z.2) (a.top z.1)).trans (hu z)
  have tail := (words203 hg hk hp v hv o u _ hu').2
  refine le_trans ?_ (levelMeanConst187 hg _).le
  apply levelMeanMono187
  intro k
  let l := k.val + 1
  obtain ⟨hw,he,hs⟩ := h k
  have low := low1543 d sys p₀ pr q i.M l i.basis b e he
  exact top263 (value228 (XZ d a.p) sys pr l i.M (debit228 d a.p id sys pr l))
    (tariff1493 d a.p p₀ i.M (q.width l)) 0 u (B:=radius203 G cap)
    (R:=(Count d:ℝ)*R) (e:=(Count d:ℝ)*e) hW (mul_nonneg (Nat.cast_nonneg _) hR)
    hw (monotone228 _ _ _ _ _ _) tail low hs

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.terminal1543
