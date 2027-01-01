import AO76Perturb

namespace Erdos366.Splice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open scoped Classical

open Erdos366.Carry Erdos366.CarryCut OAI.NumberTheory.Beal.ProbeCalculus

/-- Spectral 7.6 at one cut. The modulus, angular slope and sites precede
the old data, any scaling and all target images. The physical body and
the joined reading use the same maps and the same three sites. -/
theorem one_cut {H S Y : ℝ} (hH : 0 ≤ H) (hS : 1 ≤ S) (hY : 0 ≤ Y) :
    ∃ r : ℕ, Real.exp (Y+S) ≤ (modulus r : ℝ) ∧ (modulus r : ℝ) ≤ 2*Real.exp (Y+S) ∧
    ∃ t : ℝ, 0 < t ∧ ∀ (I J K : Sector), I.Bisect J K →
    ∃ (P : Plane) (d : ℝ), 0 ≤ d ∧ (∀ a ∈ I, temp a P ≤ d) ∧
      (∀ a ∈ J, H ≤ temp a P) ∧ K.w ({0} ∪ {P}) - K.w {0} ≤ H^2/(4*t) ∧
    ∀ {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X]
      (x : X → ι → ℤ), (∀ a j, ((x a j).natAbs : ℝ) ≤ Real.exp Y) →
    ∀ {A : Env X}, A.Typed I x →
    ∀ s : ℝ, 0 ≤ s →
      let Γ := arena A J K (Box ι r)
      (∀ (w : X × Fresh ι r) (i : ι), ((keep w i).natAbs : ℝ) ≤ Real.exp (Y+S)) ∧
      (∀ {L : PriceModel} {b : Body L X}, b.Sep → Holds b (tap L 0 x) →
        let B := cut b x r d P H s
        let E := errorBound (Fintype.card ι) s H S
        let Δ := B.cost Γ - b.cost A - (seed L (Box ι r) (s*d)).cost (world J K (Box ι r))
        B.Sep ∧ Γ.Typed J keep ∧ Holds B (tap L 0 keep) ∧
        Holds B (tap L 0 (old x r)) ∧ Γ.Typed I (old x r) ∧
        0 ≤ Δ ∧ Δ ≤ E ∧ ∀ c : Body L X,
          |((B + c.comap Prod.fst).cost Γ - B.cost Γ) - ((b+c).cost A - b.cost A)| ≤ E) ∧
      ∀ {α : Type} {u : Ultrafilter α} (T : Series u) {G : α → Type} [∀ i, Finite (G i)]
        [∀ i, AddCommGroup (G i)] (φ : ∀ i, (ι → ℤ) →+ G i),
        ((Probe.mask J 0 (up (s*H)) : Probe T I G).read
          (fun i w => φ i (old x r w - keep w)) : Read T (fun _ : α => Γ)) ≤
          Read.tap (up (s*d)) (fun _ => diff (reduce r ∘ x)) ⊔
          Read.tap (s • P) (fun _ => discarded) ⊔
          Read.tap (up (s*H)) (fun _ => vector r x) := by
  obtain ⟨r,hm,hu,_,t,ht,hg,site_choice⟩ := two_taps hY hS hH
  refine ⟨r,hm,hu,t,ht,?_⟩
  intro I J K h
  obtain ⟨a,ha⟩ := boundary h
  obtain ⟨P,_,hp,hk,_⟩ := site_choice J K a ha
  obtain ⟨d,hd,hp'⟩ := dominate P I
  have hl : 0 ≤ Real.log (modulus r) := Real.log_nonneg (by
    unfold modulus; push_cast; linarith [(Nat.cast_nonneg (α := ℝ) r)])
  have hw : Real.log (modulus r) * (K.w ({0} ∪ {P}) - K.w {0}) ≤ H*S*Real.exp (-S) :=
    (mul_le_mul_of_nonneg_left hk hl).trans (by simpa using hg 1)
  refine ⟨P,d,hd,hp',hp,hk,?_⟩
  intro ι X _ _ _ _ x hv A tx s hs
  refine ⟨keep_bound hu,?_,?_⟩
  · intro L b hb hx
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := cut_structure hb tx hx J K r d P H s
    obtain ⟨h₆,h₇⟩ := net_cost h hd hH hs hS hm hw hb tx hx hv
    exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,perturb h hd hH hs hS hm hw hb tx hx hv⟩
  · intro α u T G _ _ φ
    exact read_mask x r h tx hp' hp hH hs φ

end
end Erdos366.Splice
