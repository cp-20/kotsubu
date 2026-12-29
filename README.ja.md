# Kotsubu (小粒)

[English](README.md) · [APIリファレンス](docs/api.md) · [ベンチマーク](https://cp-20.github.io/kotsubu/) · [ビルド手順](CONTRIBUTING.md)

Kotsubuは、Cloudflare WorkersとNode.jsで画像を縮小・変換するライブラリです。アニメーションGIFを、動きを保ったままWebPに変換できます。コーデックは同梱のWebAssemblyで動きます。外部の画像変換サービスや、実行時に必要なnpm依存パッケージはありません。

```sh
npm install kotsubu
```

オフラインで使う場合は、[GitHub Releases](https://github.com/cp-20/kotsubu/releases/latest)からビルド済みの `.tgz` をダウンロードし、`npm install` にファイルのパスを指定してください。

```js
import { readFile, writeFile } from "node:fs/promises";
import { convert } from "kotsubu/lite";

const image = await convert(await readFile("input.gif"), {
  width: 128,
  height: 128,
  quality: 90,
});
await writeFile("thumbnail.webp", image.data);
console.log(image.width, image.height, image.frames);
```

この例では縦横比を保ち、128px四方に収まるように縮小します。小さいラスター画像は拡大しません。既定の出力はQ90のWebPです。Q100未満のWebPでは細部が失われることがあり、アニメーションでは小さな変化が省かれることもあります。`lossless: true` を指定すると、**縮小後の画素**をWebPで可逆圧縮します。縮小で失われた細部は戻りません。

`kotsubu/lite` と `kotsubu` は同じ関数を提供します。AVIFやHEICも扱う場合は `kotsubu` を選んでください。入力は `Uint8Array`、`ArrayBuffer`、Node.jsの `Buffer`、バイト列の `ReadableStream` に対応します。上限はどちらも**8MiB**で、SVGだけは1MiBです。

## 目的に合う関数を選ぶ

| 目的 | 関数 | 結果 |
| --- | --- | --- |
| 形式や寸法の上限を指定する | `convert(input, options)` | 元より大きくなっても指定形式に変換。変換できない場合はエラー |
| 転送量を抑える | `optimize(input, options)` | 原本、変換したもの、軽量化したSVG (SVGの場合) から最小のものを選択。同じサイズなら原本を優先。スクリプトを含むSVGは原本のままでは返さない |
| 変換前後の寸法を調べる | `metadata(input, bounds)` | 寸法とフレーム数。ごく小さい画像への変換と同じくらいの時間がかかる |

```js
import { readFile } from "node:fs/promises";
import { optimize } from "kotsubu";

const bytes = await readFile("input.png");
const result = await optimize(bytes, { width: 256, quality: 95 });
console.log(result.action, result.contentType, result.data.byteLength);
```

画像も変換する場合は、`convert` の戻り値から `width`、`height`、`frames` を取得できます。先に `metadata` を呼ぶと、同じ変換を2回行うことがあります。

`optimize` では、原本や軽量化したSVGが選ばれると、指定した寸法を超えたり、元の形式やメタデータが残ったりします。配信時は `result.action` と `result.contentType` を確認してください。信頼できない画像を受け取る場合は `convert` でラスター画像に変換することを推奨します。SVGの無害化には使えません。

## ファイルを小さくする、時間を短くする

| 困っていること | 変えるもの |
| --- | --- |
| ファイルが大きい | `quality` を80などに下げる。見た目を保つなら `effort: "small"` で1〜3%小さくなり、時間は延びる |
| 変換に時間がかかる | `width` か `height` を小さくする。PNGなら `effort: "fast"` で7〜17%短くなる |
| 細い色の線が濁る | `colors: "fine"` (JPEGと、GIFの録画) |
| 画素を変えたくない | WebPで `lossless: true`。写真は4〜5倍の大きさになる |

それぞれの働きと代償は、[APIの説明](docs/api.md#which-option-to-change) (英語) にあります。

## Cloudflare Workersで使う

Wranglerは `workerd` 向けのエントリーポイントを選び、コンパイル済みのWasmを読み込みます。Node.js互換フラグを有効にする必要はありません。

```ts
import { convert, warmUp } from "kotsubu/lite";

// 小さい画像をいくつか変換して、よく使うコードを先にコンパイルしておく
await warmUp();

export default {
  async fetch(request: Request) {
    if (request.method !== "POST" || !request.body)
      return new Response("POST image bytes", { status: 400 });
    const out = await convert(request.body, { width: 128, height: 128 });
    return new Response(out.data, {
      headers: { "Content-Type": out.contentType },
    });
  },
};
```

[Workerの実装例](examples/worker)にはエラー処理も含めています。`request.body` はそのまま渡せます。`arrayBuffer()` で読む必要はありません。ファイル全体を受信してから、リクエストを処理するスレッドで変換します。大きな画像や長いアニメーションでは、[CPU時間の上限](https://developers.cloudflare.com/workers/platform/limits/#cpu-time)の10msを超えることがあります。本番で扱う画像でも測定してください。

## 読み込む機能を選ぶ

| インポート | 読み込み | 書き出し (`convert` と `optimize`) |
| --- | --- | --- |
| `kotsubu/lite` | JPEG、PNG、APNG、GIF、WebP、TIFF、BMP、SVG | WebP、JPEG、PNG。`optimize` ではSVGの軽量化もできる |
| `kotsubu` | liteの対応形式とAVIF、HEIC | liteの対応形式とAVIF |

どちらもアニメーションのGIF、PNG、WebPを読み込めます。形式ごとに制約があり、たとえば複数フレームの画像は静止画のJPEGに変換できません。

Workerでは、使わないコーデックもアップロード容量に含まれます。実装例のバンドルは、コードを最小化した後の非圧縮サイズで `kotsubu/lite` が約1.5MiB、`kotsubu` が約3.7MiBです。`wrangler deploy --dry-run` でアプリ全体のサイズを確認し、[Workerの上限](https://developers.cloudflare.com/workers/platform/limits/#worker-size)と比較してください。

Node.js 22.19以降のESM、またはWranglerでバンドルするモジュールWorkerで使用できます。形式ごとの制限、ストリーム処理、エラーコードは[APIリファレンス](docs/api.md)を参照してください。

## 珍しいファイルや壊れたファイル

- 規格どおりのファイルは、その変換で[保証している上限](docs/api.md#resource-bounds) (英語) までなら変換できることを目指しています。たとえばJPEGの写真なら、約5,000万画素からサムネイルを作れます。変換できないものがあれば、[お知らせください](https://github.com/cp-20/kotsubu/issues)。
- 壊れたファイルは、エラーになるか、正しくない絵になることがあります。その場合も、KotsubuのCのコードがメモリの範囲の外を読み書きしないように作っています。

これを、ランダムに作ったファイルと壊れたファイル、合わせて数百万個で試しています。Cのコードの大部分には、2つ目の点と、変換に必要なメモリ、ファイルを読む処理の多くの部分について、計算機で検査した証明もあります。その後に変わったコードは、テストだけで確かめています。変換全体の証明はありません。AVIFとHEICを扱うライブラリにも、証明はありません。何を証明し、何をテストだけで確かめたかは、[こちら](docs/correctness.md) (英語) にあります。

## 性能

[![Kotsubuとwasm-image-optimizationのCPU時間](https://raw.githubusercontent.com/cp-20/kotsubu/main/docs/comparison.svg)](https://cp-20.github.io/kotsubu/)

グラフはKotsubu 0.3.0のものです。点の1つずつが、公開されている画像を360×360ピクセル以内、Q80のWebPに変換したときの、CloudflareでのCPU時間の見積もりです。約80万画素の写真のCPU時間は、ローカルのworkerdで3.0ms、wasm-image-optimization 2.0.15では40msでした。Cloudflareではこの測り方の約2倍かかるので、グラフではこの写真は6.1msです。グラフで10ms以内に収まるのは、この写真の92%、スクリーンショットの93%、SVGの図形の96%です。10msは、Workers Freeが1リクエストに許すCPU時間です。

<!-- TODO(coordinator): 写真は数え直すかもしれない。docs/limits.md を参照 -->

このバージョンは、同じ画像を別の道具で数えました。[見積もり方](docs/limits.md) (英語) もグラフとは別です。この数え方で10ms以内に収まる枚数は、次のとおりです。

| 元の画像 | 0.3.0 | このバージョン |
| --- | --- | --- |
| JPEGの写真 (約80万画素) | 120枚中109枚 | 120枚中108枚 |
| PNGのスクリーンショット | 120枚中112枚 | 120枚中110枚 |
| SVGの図形 | 118枚中113枚 | 118枚中114枚 |

画素数の多い写真、AVIF、長いアニメーションは、10msを超えます。どんな画像が収まるかと、残りを無料枠のDurable Objectで変換する方法は、[こちら](docs/limits.md) (英語) にまとめています。

既定のQ90では、これらの画像のファイルは合計で0.3.0より13%小さく、時間はほぼ同じです。Q80のJPEGは2%小さく、時間は14%短くなりました。

[ベンチマーク](https://cp-20.github.io/kotsubu/)では、すべての画像の時間、サイズ、画質と、種類ごとのメモリ使用量を見られます。手元の写真やスクリーンショットにかかる時間の見積もりもできます。[自分で測ることもできます](bench/README.md)。

## ライセンス

新規コードは[MIT](LICENSE)です。同梱のコーデック、フォント、改変元のコードにはそれぞれのライセンスが適用されます。[依存物の一覧](docs/third-party.md)とnpmパッケージ内の `dist/THIRD_PARTY.txt` を参照してください。LGPLのHEICデコーダーのソースと再リンク手順は `dist/relink/` に同梱しています。
