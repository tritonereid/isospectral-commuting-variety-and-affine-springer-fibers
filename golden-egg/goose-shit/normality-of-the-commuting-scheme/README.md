# 《Normality of the commuting scheme》第二稿 · Lean 4 条件证明

对应三页 PDF 的 Theorem 和 Proposition。入口在 `Commuting/V2/Theorem.lean`。所有假设都是 Lean 的显式参数或通常的类型类参数。

| 入口 | 引文输入 | 结论 |
| --- | --- | --- |
| `Commuting.V2.proposition` | Gi 4.5.3、St 0GEW 用于 Kb | 指定回拉有保持双分次的环境多项式环线性左逆 |
| `Commuting.V2.normality` | 同上 | 指定的双分次固定环同构、整环、整闭 |
| `Commuting.V2.main` | 上述两项及 Gi 1.3.5 | 同构、整环、整闭和 Cohen–Macaulay 性 |

## 结论是什么

基域是代数闭特征零域，可取复数。输入是有限维、根基为中心的李代数、Cartan 子代数、正根选择与两组基。作用群采用内伴随群，Weyl 群由其在 Cartan 上诱导的作用构造。交换概形坐标环 `Coord e` 是多项式环模括号方程理想的商，未先取根。带标记约化像环是由两个伴随坐标和两个 Cartan 坐标生成的函数代数。`Inner.Xnorm e H` 是它在分式域中的整闭包。

`Paper.Conclusion` 要求同构在每个元素上与回拉相等，并逐个检查双次数。它还要求原始商环为整环、整闭且 Cohen–Macaulay。`CohenMacaulay R` 在该工程中定义为 Noether 环且对每个极大理想 m，存在位于 m 的全局弱正则序列，其长度等于 m 的高度。这给出各极大理想处的满深度判据。

## 引文怎样进入 Lean

* `Ginzburg e C t` 是具体 `sections e C t` 的 `Gi453`。它给出 Kn 的非零次上同调消失，并给出零次上同调与 `Xnorm` 在四组坐标多项式环上的模同构。此处只使用 Gi 推论 4.5.3 所给同构的模结构。双分次缩回、固定环同构和原始商环的任何正则性都没有列入该输入。
* `Stacks e C t` 是 [Stacks Project 0GEW](https://stacks.math.columbia.edu/tag/0GEW) 的坐标模型实例。左边是旗丛上内部 Hom 的 Čech 总复形，右边是有限投射代表的移位对偶。输入包含导出范畴里的比较同构及其对标记多项式乘法的自然性。相对对偶化复形按论文写成 det(T)[d−n]，这里已计入基底的移位 d。外乘给出的局部自对偶，以及导出同构的链代表和自伴同伦，另有 Lean 证明。
* `Gi135 e` 是约化商的正规化为 Cohen–Macaulay 的断言。在已经证明原商环为整闭整环之后，才把该断言沿同构传回。Gi 1.5.1(i) 的固定环部分在原库有独立证明，本入口可直接用分母论证。

这两个几何输入采用论文中具体对象的坐标与 Čech 表述。将一般概形上的超上同调、推前和例外逆像与这些表达统一起来，包含在引用的专门化中。本项目没有从 mathlib 的一般层论另证这些比较，也不声称已经证明完整的 Stacks 固有态射对偶定理或 Ginzburg 所用的 Hodge 模理论。

## 从输入到结论

1. `FormsV2.Simplex` 的 q 单形给出同一旗的 q+1 个标架和属于该 Borel 的一对元素。`FormsV2.Polynomial` 定义正则函数。`V2.Total` 以外次数 q−i 构成总次数 i 的项，Čech 部分带符号 (−1)ⁱ。
2. `LayerV2` 与 `V2.Flag` 给出 Cartan 因子数的有限滤过，处理换标架、分层和移位。由式（1）得到理想部分的非负次消失、式（2）的零次模同构和有限投射替代。该主定理依赖包只需要式（2）的模版本。
3. `V2.Internal` 和 `V2.Pair` 把外积配对写成带行列式系数的内部 Hom 复形同构。`V2.Relative`、`V2.Stacks` 和 `V2.Duality` 使用 Stacks 输入。
4. `V2.Direct` 构造转置并在正则 Cartan 标记点上检测它。对任意约化像环元素，提升到标记多项式环，再用乘法自然性。这里采用与第 3 页不同的证明，以局部检测和 Weyl 迹公式代替逐层追踪整个有限 étale 覆盖的转置。
5. `ShortV2.Origin` 在两个正则开集上得到投影单射及迹公式，在原点推出 τ(1) 的常数项非零。`V2.Retraction` 提取双分次对角项并除以该常数。`ShortV2.Main` 从左逆得到正规性，再处理固定环和 Cohen–Macaulay 性。

## 复现与审计

解压完整 ZIP。单独的入口文件便于阅读，运行时需要其余模块。工具链为 Lean 4.24.0，mathlib 版本由清单锁定为 v4.24.0。

```sh
lake exe cache get
bash verify.sh
```

核对 `verification.txt`。脚本会确认入口导入了全部项目源码、执行 Lake 构建并运行 `Audit.lean`。审计对项目产生的全部声明递归收集公理依赖，仅放行 Lean 的 `propext`、`Classical.choice`、`Quot.sound`。公理检查不会消去定理参数。可在项目中另建检查文件查看实际类型。

```lean
import Commuting
#check Commuting.V2.proposition
#check Commuting.V2.normality
#check Commuting.V2.main
#print Commuting.V2.SectionModel.Gi453
#print Commuting.V2.Stacks
#print Commuting.V2.Tag0GEW
#print Commuting.V2.Comparison
#print Commuting.V2.Gi135
#print Commuting.Paper.Conclusion
#print Commuting.CohenMacaulay
```

本包只含三个入口的传递导入及审计。按所有 `.lean` 文件的换行符计数，包括空行、注释、根模块和审计，合计 31,500 行。v12 的 62,392 行为旧工程全部源码，两者范围不同。源码可读性优先，未以压成长行的方法减少行数。
