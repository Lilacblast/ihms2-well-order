# 良序证明导读

先读 [StandardOrder.lean](IHMS2/StandardOrder.lean) 的结论，再沿 [LimitTerms.lean](IHMS2/LimitTerms.lean) 和 [GeneratedWell.lean](IHMS2/GeneratedWell.lean) 向内看，可以把整份证明分成五个问题。

## 1　要排除什么样的降链

`Public.Standard` 由最大项、零和基本列展开生成。每一步的下标可以是任意自然数。`Public.Earlier` 把最大项放在所有矩阵之后，有限矩阵按列比较，每列从第 0 行开始，未写出的末行视为零。相同前缀下，列数少的矩阵较小。定义见 [LimitTerms](IHMS2/LimitTerms.lean) 和 [SecondColumn](IHMS2/SecondColumn.lean)。

对一个固定项反复展开，每步都比原项小，这是局部结论。良序定理要排除的降链更一般。相邻项可以沿完全不同的路径从最大项到达，唯一要求是后面的项在上述顺序下严格更小。

`Public.noDescent` 先略去首项，使后面全是有限矩阵。由 `standardIff` 转到 `Generated`，再使用 `generatedWell`。由此导出每个非空子集有最小元和严格关系的 `WellFounded`。

## 2　基本列如何限制子树

矩阵第 0 行给出有序森林的先序深度。每一更高行沿低一行的祖先链查找父亲。展开时，末列若全零就删除它。否则找到末列最高的正行，在该行按试验结果选出复制根，接入相应的块。见 [ActualProgram](IHMS2/ActualProgram.lean)、[PhysicalRoots](IHMS2/PhysicalRoots.lean) 和 [EngineSelection](IHMS2/EngineSelection.lean)。

比较两个位置之后的结构时，位置之前的父指针保留原地址，内部指针改读从该位置算起的相对地址。这使复制前后的首差可以对齐。证明分别检查插入块接缝、块内位置和更早候选。若只检验接缝，块内新出现的试验还没有得到保证。

- [SeamBarrier](IHMS2/SeamBarrier.lean) 和 [InnerBarrier](IHMS2/InnerBarrier.lean) 处理这两类试验。
- [GeneratedWell](IHMS2/GeneratedWell.lean) 的 `copyTests` 和 `generatedCertified` 从生成过程推出所需的局部性质。
- [ObservedRange](IHMS2/ObservedRange.lean) 的 `observationRange` 给出同标签返回的范围不等式。这条约束控制了换基点后子树值可能上升的情形。

## 3　为什么不能只递归比较更小的子树

以一个真子树为新根，节点数会减少，但原本指向外部的父亲和内部的父亲扮演不同角色。换基点后，子树的比较值可能变大。第一次回落到基点高度或更低时，直接删掉这棵返回子树还会丢失在另一条父链上继续比较的信息。

证明在相应字段留下标记，保留完整的位置结构。同一批比较使用一致的标记次序，记录这些标记所对应的投影族以及它们的良序依据。[ProjectionLink](IHMS2/ProjectionLink.lean) 处理连续投影，[WholePromotion](IHMS2/WholePromotion.lean) 处理把比较移到上一行时要保留的条件。[FiniteSlots](IHMS2/FiniteSlots.lean) 把一次比较实际涉及的有限个标记放进共同的有序表。

## 4　如何处理同标签反复返回

这里使用良拟序的坏序列方法。给定比较关系，如果无限列里不存在任何先后可比较的好对，就称它为坏序列。

[SelectiveGap](IHMS2/SelectiveGap.lean) 的 `Problem.selectiveGap` 考察沿若干次投影可达的前项。对端点 $x,z$，只在中间每个值 $t$ 满足 $x\le t$ 或 $z\le t$ 时，才把该路径作为允许的替换。有时还要指定第一步。证明从坏列构造更小的候选，并在极限处使用每个固定位置最终稳定的事实。稳定性来自每次真正替换都会严格减少一个自然数度量。

[ObservationGap](IHMS2/ObservationGap.lean) 的 `Observations.sameLabel` 把这条选择引理应用到同标签的观察点。若第一步使值增大，前一节的范围不等式提供对后续比较的限制。再将同标签结论与完整值恢复、最高层和逐层归纳接合。可从 [LayerInduction](IHMS2/LayerInduction.lean)、[Upward](IHMS2/Upward.lean) 和 [SourceForest](IHMS2/SourceForest.lean) 查看这些步骤。

## 5　为什么任意有限行数都适用

[SourceSequence](IHMS2/SourceSequence.lean) 的 `fixedHeight` 排除了同一个固定行界内的无穷严格降链。还必须证明一条假想降链确实有共同行界。

对至少两列的生成矩阵，第一列全零，第二列由连续的 $n$ 个一和后续的零构成，整项在第 $n$ 行及其后全零。若另一个生成矩阵严格较小，它的第二列不能要求更多行。空矩阵和只有一列的情形直接处理。[SecondColumn](IHMS2/SecondColumn.lean) 的 `heightBound` 和 `fromFixed` 因而把整条降链放进由首个有限项决定的同一行界，得到矛盾。

## 从数组程序核对

[LoadedArrays](IHMS2/LoadedArrays.lean) 给出数组函数 `step`。在 [ArrayOrder](IHMS2/ArrayOrder.lean) 中，`Reach` 只有两种构造方式，从最大项开始，或对可达项再调用一次 `step`。`reachIff` 证明这个定义与前面的数学定义相合，零也可以由三次下标 0 的展开到达。

数组的同一列可写成不同长度，例如 `[1]` 和 `[1,0]`。`canonical` 消去这种冗余。[ArrayWell](IHMS2/ArrayWell.lean) 证明规范可达数组与标准矩阵之间的对应既单射又满射，并保持严格顺序。这给出数组版的良序定理。

回到 [README](README.md) 查看构建和核查命令。
