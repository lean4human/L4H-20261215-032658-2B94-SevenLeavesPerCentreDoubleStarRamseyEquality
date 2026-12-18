import Target

/-!
A three-colouring of K16 with no copy of D(7,7) whose edges omit a colour.

Vertex `x` of `Fin 16` has base `x % 14`. Two vertices with the same base get
colour 0. Otherwise the edge takes the colour of the two bases in the
fourteen-vertex colouring `witnessTable` of the trureturing module
`D5/S3/Combinatorics/Graph/BalancedDoubleStars/SixLeafWitness.lean`
(Apache-2.0, commit 1c00a7cd62354874251d1caf1812b7e169b7e0b3). This is the
blow-up colouring of `BlowupLowerBound.lean` in the same directory, taken at
sixteen vertices.

In each colour class every two vertices joined by an edge of another colour
have a common neighbour. A copy omitting colour `c` joins its two centres by
an edge of another colour. Their common `c`-neighbour is neither a centre nor
a leaf, because each leaf meets its centre by an edge of another colour. A
copy uses all sixteen vertices, so no such copy exists.
-/

/-- Rows of the fourteen-vertex colouring from trureturing `SixLeafWitness`. -/
def DS7.table : List (List (Fin 3)) :=
  [[0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2],
   [0, 0, 0, 0, 0, 1, 2, 2, 2, 0, 1, 1, 1, 2],
   [0, 0, 0, 2, 2, 0, 1, 1, 2, 1, 0, 1, 2, 0],
   [0, 0, 2, 0, 2, 0, 1, 2, 0, 1, 2, 0, 1, 1],
   [0, 0, 2, 2, 0, 1, 0, 0, 1, 1, 1, 2, 0, 2],
   [1, 1, 0, 0, 1, 0, 0, 1, 0, 1, 2, 2, 2, 2],
   [1, 2, 1, 1, 0, 0, 0, 2, 2, 0, 1, 0, 2, 2],
   [1, 2, 1, 2, 0, 1, 2, 0, 0, 0, 0, 2, 1, 1],
   [1, 2, 2, 0, 1, 0, 2, 0, 0, 2, 2, 1, 0, 1],
   [2, 0, 1, 1, 1, 1, 0, 0, 2, 0, 2, 2, 1, 0],
   [2, 1, 0, 2, 1, 2, 1, 0, 2, 2, 0, 0, 0, 1],
   [2, 1, 1, 0, 2, 2, 0, 2, 1, 2, 0, 0, 1, 0],
   [2, 1, 2, 1, 0, 2, 2, 1, 0, 1, 0, 1, 0, 0],
   [2, 2, 0, 1, 2, 2, 2, 1, 1, 0, 1, 0, 0, 0]]

/-- The colour of the edge between two vertices of `Fin 16`. -/
def DS7.col (x y : Fin 16) : Fin 3 :=
  if x.val % 14 = y.val % 14 then 0
  else (DS7.table.getD (x.val % 14) []).getD (y.val % 14) 0

theorem DS7.col_comm : ∀ x y : Fin 16, DS7.col x y = DS7.col y x := by
  decide

/-- The colouring of the complete graph on `Fin 16`. -/
def DS7.colouring : SimpleGraph.TopEdgeLabeling (Fin 16) (Fin 3) :=
  SimpleGraph.EdgeLabeling.mk (fun x y _ => DS7.col x y) (fun x y _ => DS7.col_comm y x)

theorem DS7.adj_iff (c : Fin 3) (x y : Fin 16) :
    (DS7.colouring.labelGraph c).Adj x y ↔ x ≠ y ∧ DS7.col x y = c := by
  rw [SimpleGraph.TopEdgeLabeling.labelGraph_adj]
  exact ⟨fun ⟨h, hc⟩ => ⟨h, hc⟩, fun ⟨h, hc⟩ => ⟨h, hc⟩⟩

/-- Every pair whose edge avoids colour `c` has a common `c`-neighbour. -/
theorem DS7.two_step : ∀ (c : Fin 3) (x y : Fin 16), x ≠ y → DS7.col x y ≠ c →
    ∃ z : Fin 16, z ≠ x ∧ z ≠ y ∧ DS7.col x z = c ∧ DS7.col y z = c := by
  decide

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨c, f, hf⟩ := h DS7.colouring
  have avoid : ∀ u v, ((DS7.colouring.labelGraph c)ᶜ).Adj (f u) (f v) →
      f u ≠ f v ∧ DS7.col (f u) (f v) ≠ c := by
    intro u v huv
    rw [SimpleGraph.compl_adj, DS7.adj_iff] at huv
    exact ⟨huv.1, fun hc => huv.2 ⟨huv.1, hc⟩⟩
  have hcentre := avoid _ _ (hf (Sum.inl false) (Sum.inl true) Bool.false_ne_true)
  obtain ⟨z, hzx, hzy, hxz, hyz⟩ :=
    DS7.two_step c (f (Sum.inl false)) (f (Sum.inl true)) hcentre.1 hcentre.2
  have hz : f (f.symm z) = z := f.apply_symm_apply z
  rcases hu : f.symm z with (b | (j | j))
  · rw [hu] at hz
    cases b
    · exact hzx hz.symm
    · exact hzy hz.symm
  · rw [hu] at hz
    have hleaf := avoid (Sum.inl false) (Sum.inr (Sum.inl j))
      (hf (Sum.inl false) (Sum.inr (Sum.inl j)) rfl)
    rw [hz] at hleaf
    exact hleaf.2 hxz
  · rw [hu] at hz
    have hleaf := avoid (Sum.inl true) (Sum.inr (Sum.inr j))
      (hf (Sum.inl true) (Sum.inr (Sum.inr j)) rfl)
    rw [hz] at hleaf
    exact hleaf.2 hyz
