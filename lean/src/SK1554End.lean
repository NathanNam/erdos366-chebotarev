import SK1554Signal
import SK1551End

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


open Global366.GainLink.Packet Global366.GainLink Global366.RealLocal Finset
set_option maxHeartbeats 5600000
set_option maxRecDepth 18000

variable (p₀ : ℕ → ℕ)

omit [IsGalois ℚ E] in
theorem row1554 :
    ∀ᶠ G : ℕ in atTop, ∀ p : ℕ, p.Prime → (G:ℝ)^6 ≤ Real.log p →
    ∀ {cap W : ℝ} (t : List (Move1493Wide d G cap)) (q : Array1497Wide d p₀ t W)
      (i : Move1493Wide d G cap) (z : Fin q.p.A × Fin (Count d)),
    (∀ x y, q.p.mix x y = ∏ b, grid1498Wide d t b (q.word x b) (q.word y b)) →
    ∀ (g : Gal(E/ℚ)) (u : ℝ) (a : ℕ) (A : Fin q.p.A × Alphabet d → Prop) [DecidablePred A],
    ((z.2 ∈ pivots (jetSubspace d i.M 1 g u a) ∧
       ∀ x, active185 d g u a x.2 → A x) ∨
     (∃ (r : Fin (G-1)) (m : Move1493Wide d G cap), t.reverse[r.val]? = some m ∧
       (rank1543 d p₀ t q z).1 r ∈ pivots (jetSubspace d m.M 1 g u a) ∧
       ∀ x, active185 d g u a (q.word x.1 r) → A x)) →
    ∃ (D : 𝓞 E) (k : ℕ) (f : Fin k → Fin q.p.A × Fin (Count d)) (w : Fin k → 𝓞 E)
      (c : Fin q.p.A × Alphabet d → 𝓞 E),
      k ≤ Count d ∧ (∀ v : PPlace E p, v.val.abv (D:E) = 1) ∧
      (∀ l, rank1543 d p₀ t q (f l) < rank1543 d p₀ t q z) ∧
      ∀ b y, D * observed1554 d p₀ t q i z b y =
        (∑ l, w l * observed1554 d p₀ t q i (f l) b y) +
        ∑ x ∈ univ.filter A, c x * (XZ d q.p).value x.1 b x.2 y := by
  filter_upwards [current1551 d p₀,history1551 d p₀] with G now old p hp hb cap W t q i z hm g u a A inst h
  have use (B : Fin q.p.A × Alphabet d → Prop) (sub : ∀ x, B x → A x)
      (D : 𝓞 E) (k : ℕ) (f : Fin k → Fin q.p.A × Fin (Count d)) (w : Fin k → 𝓞 E)
      (hk : k ≤ Count d) (unit : ∀ (v : PPlace E p) (τ : Gal(E/ℚ)), v.val.abv (τ (D:E)) = 1)
      (lt : ∀ l, rank1543 d p₀ t q (f l) < rank1543 d p₀ t q z)
      (eq : ∀ x, ¬B x → D * coefficient1551 d p₀ t q i z x =
        ∑ l, w l * coefficient1551 d p₀ t q i (f l) x) :
      ∃ c : Fin q.p.A × Alphabet d → 𝓞 E,
      k ≤ Count d ∧ (∀ v : PPlace E p, v.val.abv (D:E) = 1) ∧
      (∀ l, rank1543 d p₀ t q (f l) < rank1543 d p₀ t q z) ∧
      ∀ b y, D * observed1554 d p₀ t q i z b y =
        (∑ l, w l * observed1554 d p₀ t q i (f l) b y) +
        ∑ x ∈ univ.filter A, c x * (XZ d q.p).value x.1 b x.2 y :=
    ⟨_,hk,fun v => unit v 1,lt,restrict1554 d p₀ t q i z D f w A
      (fun x hx => eq x (fun e => hx (sub x e)))⟩
  rcases h with ⟨pivot,sub⟩ | ⟨r,m,hr,pivot,sub⟩
  · obtain ⟨D,k,f,w,hk,hu,hl,he⟩ := now p hp hb t q i z g u a pivot
    exact ⟨D,k,f,w,use _ sub D k f w hk hu hl he⟩
  · obtain ⟨D,k,f,w,hk,hu,hl,he⟩ := old p hp hb t q i z r m hr hm g u a pivot
    exact ⟨D,k,f,w,use _ sub D k f w hk hu hl he⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.row1554
