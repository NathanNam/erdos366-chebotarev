import SK1687Raw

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


open Erdos366.QuotientTerm
open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.Phases
open Erdos366.GroupOrder
open Global366.GainLink.Packet
open scoped BigOperators NumberField
set_option maxHeartbeats 980000
set_option maxRecDepth 15000
omit [IsGalois ℚ E]
variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)
  (r : Run1530 d sys p₀ pr cap Z C shape current G) (t : List (Move1493Wide d G cap))
  (j : Fin (G^2))
variable {κ : ℝ}

theorem primary1687 (ht : t.length + 1 ≤ G) (hκ : 0 < κ) :
    let q := schedule1530 d sys p₀ pr cap Z C shape current r t j
    let a := position1580 (by omega : 0 < G)
    let v := picks1509Wide d t j ∘ a
    ∀ (x : Fin q.p.A × Alphabet d) (k : Fin (G-1)) (_hk : k.val < t.length) (m : Fin d.mesh.N)
      (l : L) (g : Gal(E/ℚ)) (J : Band),
      (l,g,J) ∈ now d q.p (col1557 d p₀ t q x (.inl k)) →
      J.lo ≤ (piece1567 d m).lo → (piece1567 d m).hi ≤ J.hi →
      let D := (piece1567 d m).scale _ (pos1579 d r.B r.t a v hκ (.inl k))
      ∃ U : Band, physical1576 d g q.p x.1 x.2 l U ∧
        Set.Icc (D.lo*κ) (D.hi*κ) ⊆ Set.Icc U.lo U.hi := by
  intro q a v x k hk m l g J mem lo hi D
  let s := letter1518 d ∘ word1509Wide d p₀ t q x
  let u := picks1509Wide d t j
  let c := Real.exp (r.t (site1512 r.B (v (.inl k)) (a (.inl k))) + offset1518 d)
  have cp : 0 < c := Real.exp_pos _
  have m0 : (l,g,J) ∈ now1512 d current (word1509Wide d p₀ t q x (a (.inl k))) := by
    rw [show a (.inl k) = position1580 (by omega : 0 < G) (.inl k) from rfl,letter1687 d p₀ t q ht x k hk]
    exact mem
  let R := entry1502 G c cp (l,g,J)
  have m1 : R ∈ (requested1510 r.B (s (a (.inl k))) (a (.inl k)) (u (a (.inl k)))).map
      (Erdos366.Phases.shift r.t) := by
    have perm := presentAt1512 d r.B (letter1518 d) r.t (v (.inl k)) current (offset1518 d)
      r.translated (a (.inl k)) (word1509Wide d p₀ t q x (a (.inl k)))
    exact perm.mem_iff.mpr (List.mem_map.mpr ⟨_,Finset.mem_toList.mpr m0,rfl⟩)
  have ins := installed1687 r.B s u (a (.inl k)) (.inl rfl) (t.length+1)
    (show k.val < t.length+1 by omega) ht
  have hr := List.map_subset (Erdos366.Phases.shift r.t) ins m1
  obtain ⟨U,hu,h₁,h₂⟩ := raw1687 d sys p₀ pr cap Z C shape current r t j ht x R hr
  refine ⟨U,hu,Set.Icc_subset_Icc ?_ ?_⟩
  · rw [←h₁]
    change c * J.lo ≤ c / κ * (piece1567 d m).lo * κ
    rw [mul_right_comm,div_mul_cancel₀ _ hκ.ne']
    exact mul_le_mul_of_nonneg_left lo cp.le
  · rw [←h₂]
    change c / κ * (piece1567 d m).hi * κ ≤ c * J.hi
    rw [mul_right_comm,div_mul_cancel₀ _ hκ.ne']
    exact mul_le_mul_of_nonneg_left hi cp.le

theorem extra1687 (ht : t.length + 1 ≤ G) (hκ : 0 < κ) (hc : 1 ≤ C) :
    let q := schedule1530 d sys p₀ pr cap Z C shape current r t j
    ∀ (x : Fin q.p.A × Alphabet d) (a : extra1577 r.B) (_ha : a.1.val < t.length+1),
      let D := auxiliary1579 r.B r.t hc r.caps hκ a
      let g := extraAut1577 r.B a
      ∃ (l : L) (U : Band), physical1576 d g q.p x.1 x.2 l U ∧
        Set.Icc (D.lo*κ) (D.hi*κ) ⊆ Set.Icc U.lo U.hi := by
  intro q x a ha D g
  let s := letter1518 d ∘ word1509Wide d p₀ t q x
  let u := picks1509Wide d t j
  have ins := installed1687 r.B s u a.1 (.inr rfl) (t.length+1) ha ht
  let R := Erdos366.Phases.shift r.t (extraRaw1577 r.B a)
  have hm : R ∈ (initial r.B s u (t.length+1)).map (Erdos366.Phases.shift r.t) :=
    List.mem_map.mpr ⟨_,ins (extraMem1577 r.B a),rfl⟩
  obtain ⟨U,hu,h₁,h₂⟩ := raw1687 d sys p₀ pr cap Z C shape current r t j ht x R hm
  refine ⟨R.leaf,U,hu,Set.Icc_subset_Icc ?_ ?_⟩
  · rw [←h₁]
    change R.lo ≤ κ⁻¹ * R.lo * κ
    rw [mul_right_comm,inv_mul_cancel₀ hκ.ne',one_mul]
  · rw [←h₂]
    change κ⁻¹ * R.hi * κ ≤ R.hi
    rw [mul_right_comm,inv_mul_cancel₀ hκ.ne',one_mul]

theorem covers1687 (ht : t.length + 1 ≤ G) (hκ : 0 < κ) (hc : 1 ≤ C)
    (hcur : ∀ {m : ℕ} (p : Plan d m), p.current = current → currentBands d p)
    (M : slots1557 G → Rows d) (y : slots1557 G → Fin (Count d)) :
    let q := schedule1530 d sys p₀ pr cap Z C shape current r t j
    let a := position1580 (by omega : 0 < G)
    let v := picks1509Wide d t j ∘ a
    let D := physical1579 d r.B r.t a v hc r.caps hκ
    let o := height1569 (H:=extra1577 r.B) d M y
    ∀ (g : Gal(E/ℚ)) (i), i ∈ tests1569 d M y (extraAut1577 r.B) g →
    (match i with
      | .inl z => ∃ k : Fin (G-1), z.1 = .inl k ∧ k.val < t.length
      | .inr z => z.1.val < t.length+1) →
    ∀ x : Fin q.p.A × Alphabet d,
      (match i with
      | .inl l => active185 d g (middle1567 d l.2) (o g i) (col1557 d p₀ t q x l.1)
      | .inr _ => True) →
      ∃ (w : L → ℕ) (U : L → Band),
        o g i ≤ Erdos366.CoordinateGate.total w r.tree ∧ Erdos366.CoordinateGate.total w r.tree ≤ max 1 (Fintype.card L) ∧
        ∀ l, 0 < w l → physical1576 d g q.p x.1 x.2 l (U l) ∧
          Set.Icc ((D i).lo*κ) ((D i).hi*κ) ⊆ Set.Icc (U l).lo (U l).hi ∧ w l = 1 := by
  intro q a v D o g i hi inst x hx
  let Q := fun l (U : Band) => physical1576 d g q.p x.1 x.2 l U ∧
    Set.Icc ((D i).lo*κ) ((D i).hi*κ) ⊆ Set.Icc U.lo U.hi
  suffices goal : ∃ w : L → ℕ, o g i ≤ ∑ l, w l ∧ (∀ l, w l ≤ 1) ∧
      ∀ l, 0 < w l → ∃ U, Q l U by
    obtain ⟨w,lo,up,bds⟩ := goal
    obtain ⟨U,h₁,h₂,h₃⟩ := setCover1582 w r.tree r.sep r.all Q _ lo up bds
    refine ⟨w,U,h₁,h₂,?_⟩
    intro l hl
    obtain ⟨⟨p,s⟩,e⟩ := h₃ l hl
    exact ⟨p,s,e⟩
  unfold Q
  cases i with
  | inl z =>
    obtain ⟨k,hz,hk⟩ := inst
    obtain ⟨w,lo,up,m⟩ := active1580 d q.p g z.2 (hcur q.p rfl)
      (col1557 d p₀ t q x z.1) _ hx
    refine ⟨w,lo,up,?_⟩
    intro l hl
    obtain ⟨J,hJ,hlo,hhi⟩ := m l hl
    rw [hz] at hJ
    have hc' := primary1687 d sys p₀ pr cap Z C shape current r t j ht hκ x k hk z.2 l g J hJ hlo hhi
    rw [← hz] at hc'
    exact hc'
  | inr z =>
    have he : extraAut1577 r.B z = g := (Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp hi)).2
    obtain ⟨l,U,hm,hs⟩ := extra1687 d sys p₀ pr cap Z C shape current r t j ht hκ hc x z inst
    rw [he] at hm
    refine ⟨fun i => if i = l then 1 else 0,?_,?_,?_⟩
    · change 1 ≤ ∑ i : L, if i = l then (1:ℕ) else 0
      simp
    · intro i
      change (if i = l then (1:ℕ) else 0) ≤ 1
      split <;> omega
    · intro y hy
      by_cases e : y = l
      · subst y
        exact ⟨U,hm,hs⟩
      · simp [e] at hy

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.primary1687
#print axioms Erdos366.Skeleton.Neutral.extra1687
#print axioms Erdos366.Skeleton.Neutral.covers1687
