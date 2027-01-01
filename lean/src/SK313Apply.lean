import SK276End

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


section
open Global366.GainLink.Packet Global366.GainLink Global366.RealLocal
open Erdos366.Skeleton.ShortRows OAI.NumberTheory.Beal.NeutralSubstitution

variable (b : Stage d)

/-- Apply the separate-interval criterion with the actual presentation
mesh. The width is common even if the bounded-gap parameters are not. -/
theorem width313 (hr : ∀ (i : Option S) (σ : Gal(E/ℚ)) (η : ℝ), 0 < η →
    ∃ a : ℝ, 0 < a ∧ ∀ δ ∈ Set.Ioo 0 a,
      runs276 (fun j => 0 < j ∧ atBand d b.family d.mesh i σ η (Real.exp δ) j))
    {η : ℝ} (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ ∈ Set.Ioo 0 r, ∀ z : Option S × Gal(E/ℚ), ∃ gap : ℕ,
    ∀ B T : ℕ, ∃ t ≥ B, ∀ j ∈ Set.Icc t (t+T), ∃ k ∈ Set.Icc j (j+gap), 0 < k ∧
      atBand d b.family d.mesh z.1 z.2 η (Real.exp δ) k := by
  choose r hp hgood using fun z : Option S × Gal(E/ℚ) =>
    hr z.1 z.2 η hη
  obtain ⟨z,_,hle⟩ := Finset.univ.exists_min_image r Finset.univ_nonempty
  exact ⟨r z,hp z,fun δ hδ i => hgood i δ ⟨hδ.1,hδ.2.trans_le (hle i (Finset.mem_univ i))⟩⟩

/-- A period can be chosen before the lower cutoff B. The index sets
are genuine short-row bands for every block and every conjugate. -/
theorem bands313 (hr : ∀ (i : Option S) (σ : Gal(E/ℚ)) (η : ℝ), 0 < η →
    ∃ a : ℝ, 0 < a ∧ ∀ δ ∈ Set.Ioo 0 a,
      runs276 (fun j => 0 < j ∧ atBand d b.family d.mesh i σ η (Real.exp δ) j))
    {η : ℝ} (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ : ℝ, ∀ hδ : 0 < δ, δ < r →
    ∃ C > (0 : ℝ), ∀ R : ℝ, ∃ p : Nat.Primes, R ≤ Real.log p.val ∧
      ∃ m : ℕ, (m:ℝ) ≤ C * Real.log p.val ∧
        ∀ B : ℝ, ∃ k : Option S × Gal(E/ℚ) → Fin m → ℕ,
        (∀ z j, (0 < k z j ∧ atBand d b.family d.mesh z.1 z.2 η (Real.exp δ) (k z j)) ∧
          B ≤ δ*k z j) ∧
        ∀ z, CoversOrbit184 p (Nat.card (Gal(E/ℚ))) (fun j => logBand hδ (δ*k z j)) := by
  obtain ⟨r,hp,hg⟩ := width313 d b hr hη
  exact ⟨r,hp,fun δ hδ hlt => common276 _ Nat.card_pos hδ
    (fun (z : Option S × Gal(E/ℚ)) k => 0 < k ∧
      atBand d b.family d.mesh z.1 z.2 η (Real.exp δ) k) (hg δ ⟨hδ,hlt⟩)⟩


end

section
open Global366.GainLink.Packet Global366.GainLink Global366.RealLocal
open Erdos366.Skeleton.ShortRows OAI.NumberTheory.Beal.NeutralSubstitution
open WindowPrice

variable (b : Stage d) (t : Option S → ℝ) (U : ℝ) (a : Plan d G) (l : ℕ)
    (sys : WindowPrice.System E)

/-- A common ordinary prime supplies the scaled orbital covers for all
actual taps. Only the windows need verification for a trial T. -/
theorem prime313 (hr : ∀ (i : Option S) (σ : Gal(E/ℚ)) (η : ℝ), 0 < η →
    ∃ a : ℝ, 0 < a ∧ ∀ δ ∈ Set.Ioo 0 a,
      runs276 (fun j => 0 < j ∧ atBand d b.family d.mesh i σ η (Real.exp δ) j))
    {η : ℝ} (hη : 0 < η) {M : ℝ} (hg : gaps d b M t) (hf : ∀ i, 0 ≤ a.floor i) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ : ℝ, ∀ hδ : 0 < δ, δ < r →
    ∃ C > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ∀ R : ℝ,
      ∃ p : Nat.Primes, max 1 R ≤ Real.log p.val ∧
      ∃ m : ℕ, (m:ℝ) ≤ C * Real.log p.val ∧
        ∀ B : ℝ, ∃ k : Option S × Gal(E/ℚ) → Fin m → ℕ,
        (∀ z j, (0 < k z j ∧ atBand d b.family d.mesh z.1 z.2 η (Real.exp δ) (k z j)) ∧
          B ≤ δ*k z j) ∧
        (∀ z, CoversOrbit184 p (Nat.card (Gal(E/ℚ))) (fun j => logBand hδ (δ*k z j))) ∧
        ∀ T : Test E (first d a).env, plain184 d b U a l ≤ T →
        (∀ j : tapIndex184 d a, ∀ Z : ScaledModel sys.v₀ 0,
          HasWindows184 (ι := fun _ => Fin m) (cut184 d a j) Z (carrier184 d a hδ k j)
            (topY184 d t a j) (signalY184 d a j) T) →
        sys.C.cost (plain d b t U a l) - sys.C.cost T ≤ ε / Real.log p.val := by
  obtain ⟨r,hp,hb⟩ := bands313 d b hr hη
  refine ⟨r,hp,fun δ hδ hlt => ?_⟩
  obtain ⟨C,hC,hs⟩ := hb δ hδ hlt
  refine ⟨C,hC,fun ε hε R => ?_⟩
  obtain ⟨R₁,h₁⟩ := restore184 d b t U a l sys hg hf hε
  obtain ⟨R₂,h₂⟩ := good184 E
  obtain ⟨p,hu,m,hm,hp⟩ := hs (max (max 1 R) (max R₁ R₂))
  rcases max_le_iff.mp hu with ⟨hrp,ht⟩
  obtain ⟨h₁p,h₂p⟩ := max_le_iff.mp ht
  obtain ⟨v,rfl,hv⟩ := h₂ p h₂p
  refine ⟨_,hrp,m,hm,fun B => ?_⟩
  obtain ⟨k,hk,hcov⟩ := hp B
  refine ⟨k,hk,hcov,fun T hT hw => h₁ hv h₁p T hT fun j =>
    ⟨m,carrier184 d a hδ k j,fun σ => ?_,hw j⟩⟩
  exact (hcov (SlotEnergy.block j.2.2,σ)).scale a.pos


end

section
open WindowPrice Erdos366.Skeleton.ShortRows
open OAI.NumberTheory.Beal.NeutralSubstitution
open Global366.GainLink.Packet Global366.GainLink Global366.RealLocal
variable (b : Stage d) (t : Option S → ℝ) (U : ℝ) (a : Plan d G) (l : ℕ)
  (sys : WindowPrice.System E)

/-- The common prime now works for the short rows themselves.
All the non-price requirements, the unshifted cold estimate and
the full fee from the grouped comparison hold simultaneously. -/
theorem cold313 (hr : ∀ (i : Option S) (σ : Gal(E/ℚ)) (η : ℝ), 0 < η →
    ∃ a : ℝ, 0 < a ∧ ∀ δ ∈ Set.Ioo 0 a,
      runs276 (fun j => 0 < j ∧ atBand d b.family d.mesh i σ η (Real.exp δ) j)) (h : inputs d b)
    {η : ℝ} (hη : 0 < η) {M : ℝ} (hg : gaps d b M t) (hf : ∀ i, 0 ≤ a.floor i) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ r : ℝ, 0 < r ∧ ∀ δ : ℝ, ∀ hδ : 0 < δ, δ < r →
    ∃ C > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ∀ R₀ : ℝ,
      ∃ p : Nat.Primes, max 1 R₀ ≤ Real.log p.val ∧
      ∃ m : ℕ, (m:ℝ) ≤ C * Real.log p.val ∧
        ∀ B : ℝ, ∃ (k : Option S × Gal(E/ℚ) → Fin m → ℕ) (R : Sheets201 E S n m),
        (∀ z j, 0 < k z j ∧ B ≤ δ*k z j) ∧
        (∀ z, CoversOrbit184 p (Nat.card (Gal(E/ℚ))) (fun j => logBand hδ (δ*k z j))) ∧
        (∀ u σ i, shortSheet201 d b u σ η (Real.exp δ) (k (u,σ) i) (R u σ i)) ∧
        let H := top201 d t a (m := m)
        let I := band201 d a hδ k
        let W := rowWin201 d a R
        let V := price201 d a k (Real.exp δ) η A
        let F := home201 d b a
        let D := extra201 d b a k (Real.exp δ)
        let T := fixed184 d b U a l + (first d a).markers + ∑ j, Test.win (W j) (I j) (H j)
        let deficit := sys.C.cost (plain d b t U a l) - sys.C.cost T
        (fixed184 d b U a l).Taps ∧ (∀ j, (W j).tau = 0) ∧
        (∀ j (φ : E →+* ℂ) (ω : (first d a).Ω),
          ‖φ (((W j).x ω : E) / ((W j).d : E))‖ ≤ Real.exp (V j)) ∧
        Disjoint F D ∧ T.Covered (F ∪ D) ∧
        deficit ≤ ε / Real.log p.val ∧ deficit ≤ ε ∧ (m:ℝ) * deficit ≤ C * ε ∧
        (∑ j, a.κ₀ * (W j).cut.I.mass * Real.log 5 / (I j).lo) ≤ ε := by
  obtain ⟨A,hA₀,hA⟩ := signalArch201 d a
  obtain ⟨r,hp,hb⟩ := prime313 d b t U a l sys hr hη hg hf
  refine ⟨A,hA₀,r,hp,fun δ hδ hlt => ?_⟩
  obtain ⟨C,hC,hs⟩ := hb δ hδ hlt
  refine ⟨C,hC,fun ε hε R₀ => ?_⟩
  obtain ⟨p,hu,m,hm,hp⟩ := hs ε hε R₀
  refine ⟨p,hu,m,hm,fun B => ?_⟩
  obtain ⟨B₁,hfee⟩ := fee201 d a hδ m hε
  obtain ⟨k,hk,hcov,hw⟩ := hp (max B B₁)
  obtain ⟨R,hR⟩ := sheets201 d b h η (Real.exp δ) k (fun z i => (hk z i).1.2)
  have hle := hw (plain184 d b U a l + wins201 d t a R hδ k)
    (le_iff_exists_add.mpr ⟨_,rfl⟩) (fun j Z => recover201 d b t U a l R hδ k j Z)
  have hcover := cover201 d b t U a l R hδ k η hR
  rw [fixedMarkers184] at hle hcover
  have hl : 1 ≤ Real.log p.val := (max_le_iff.mp hu).1
  have hx : 0 < Real.log p.val := zero_lt_one.trans_le hl
  refine ⟨k,R,fun z i => ⟨(hk z i).1.1,(max_le_iff.mp (hk z i).2).1⟩,hcov,hR,
    fixedTaps184 d b U a l,fun _ => rfl,value201 d b a R k hR hA,
    disjoint201 d b a k _,hcover,hle,hle.trans (div_le_self hε.le hl),?_,
    hfee k (fun z i => (max_le_iff.mp (hk z i).2).2) R⟩
  apply (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg m)).trans
  apply (mul_le_mul_of_nonneg_right hm (div_nonneg hε.le hx.le)).trans
  rw [mul_assoc,mul_div_cancel₀ _ hx.ne']


end

section
open WindowPrice Erdos366.Skeleton.ShortRows
open Global366.GainLink.Packet Global366.GainLink Global366.RealLocal
variable (b : Stage d) (t : Option S → ℝ) (U : ℝ) (a : Plan d G) (l : ℕ)
  (sys : WindowPrice.System E)

/-- The original consumer, using a single test with the exact signed
endpoint shift. The only additional local reading premise is at a
resonant row over an extra prime. -/
theorem tiles313 (hr : ∀ (i : Option S) (σ : Gal(E/ℚ)) (η : ℝ), 0 < η →
    ∃ a : ℝ, 0 < a ∧ ∀ δ ∈ Set.Ioo 0 a,
      runs276 (fun j => 0 < j ∧ atBand d b.family d.mesh i σ η (Real.exp δ) j)) (h : inputs d b)
    {M : ℝ} (hg : gaps d b M t) (hf : ∀ i, 0 ≤ a.floor i)
    (hj : resonant202 d b t U a l) :
    tiles177 d b t U a l sys := by
  intro ε hε
  obtain ⟨η,hη,hlo⟩ := lower202 d b t U a l sys hε
  obtain ⟨A,_,r,hr₀,hs⟩ := cold313 d b t U a l sys hr h hη hg hf
  obtain ⟨r₁,hr₁,h₁⟩ := width202 d hη
  obtain ⟨r₂,hr₂,h₂⟩ := hj η hη
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (lt_min hr₀ (lt_min hr₁ hr₂))
  obtain ⟨h₀,hr₁',hr₂'⟩ := (show δ < r ∧ δ < r₁ ∧ δ < r₂ from
    ⟨(lt_min_iff.mp hδ').1,lt_min_iff.mp (lt_min_iff.mp hδ').2⟩)
  have hrp := Real.one_lt_exp_iff.mpr hδ
  obtain ⟨B,hB⟩ := bound202 d t a hδ hη A (h₁ δ ⟨hδ,hr₁'⟩)
  obtain ⟨K,hK,hj⟩ := h₂ δ hδ hr₂'
  obtain ⟨C,hC,hp⟩ := hs δ hδ h₀
  obtain ⟨D,hD,N₁,hN₁⟩ := log202 d.mesh hrp
  obtain ⟨N₂,hN₂⟩ := cooling202 d.mesh hrp hK
  obtain ⟨N₃,hN₃⟩ := eventually_atTop.mp (bandAvoid183 d.mesh (b.pr ∪ large d a) hrp)
  let X := (Fintype.card (Option S × Gal(E/ℚ)) : ℝ) * (K*D)
  obtain ⟨e,he₀,he₁,he₂⟩ := chooseCost202 hε (show 0 ≤ X by unfold X; positivity) hC.le
  obtain ⟨_,_,m,_,hband⟩ := hp e he₀ 0
  obtain ⟨N₄,hN₄⟩ := hj m
  let N := max (max N₁ N₂) (max N₃ N₄)
  obtain ⟨k,R,hk,_,hR,htaps,htau,hval,hdis,hcover,_,hdef,hprod,hfee⟩ :=
    hband (max B (δ*N))
  have hk' := late202 k N (fun z i => (hk z i).2) hδ
  have hN (z i) : N₁ ≤ k z i ∧ N₂ ≤ k z i ∧ N₃ ≤ k z i ∧ N₄ ≤ k z i := by
    have hle := (hk' z i).2
    unfold N at hle
    simp only [max_le_iff] at hle
    exact ⟨hle.1.1,hle.1.2,hle.2⟩
  refine ⟨fixed184 d b U a l,index201 d a (m := m),inferInstance,rowWin201 d a R,
    band201 d a hδ k,top201 d t a,price201 d a k (Real.exp δ) η A,
    extra201 d b a k (Real.exp δ),htaps,htau,hval,hdis,hcover,hdef.trans he₁,?_,
    hfee.trans he₁,?_,?_⟩
  · have ht := tapCost202 d b (fun u => t u - delta d u + 3*η) U a l R hδ k sys
      (shift202 d t a hδ k η A) (hB m k (fun z i => (hk' z i).1))
    rw [fixedMarkers184] at ht
    exact ht.trans hlo
  · intro p hp v
    have hw := warm202 d b t U a l R hδ k sys p v η hR
      (fun z i => hN₃ _ (hN z i).2.2.1 p hp)
    rw [fixedMarkers184] at hw
    exact hw
  have hsum := extras202 d b t U a l R hδ k sys hK hD.le (mul_nonneg hC.le he₀.le)
    h hR (fun z i => hN₁ _ (hN z i).1) (fun z i => hN₂ _ (hN z i).2.1)
    (hN₄ k R (fun z i => (hN z i).2.2.2) hR)
  rw [fixedMarkers184] at hsum
  exact (hsum hprod).trans he₂


end



end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.width313
#print axioms Erdos366.Skeleton.Neutral.bands313
#print axioms Erdos366.Skeleton.Neutral.prime313
#print axioms Erdos366.Skeleton.Neutral.cold313
#print axioms Erdos366.Skeleton.Neutral.tiles313
