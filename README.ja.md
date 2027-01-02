# Kotsubu (小粒)

[English](README.md) · [APIリファレンス](docs/api.md) · [ベンチマーク](https://cp-20.github.io/kotsubu/) · [ビルド手順](CONTRIBUTING.md)

**大きな画像を、自分のWorkerで小さいファイルにして配信できます。Cloudflareの無料プランでも動きます。** ブラウザごとに、表示できる中で一番小さいファイルを返します。写真ならAVIFなどです。アニメーションGIFは動きを保ちます。JPEGの写真は2億画素まで、[PNG、WebP、TIFF、AVIFは5,000万画素まで](docs/api.md#resource-bounds)です。コーデックはWebAssemblyで、Cloudflare Workers、Node.js、Bun、Deno、Webページで動きます。外部の画像変換サービスも、ほかのnpmパッケージも要りません。

```sh
npm install kotsubu
```

### Cloudflare Workersで

```js
import { Kotsubu } from "kotsubu";
import { cloudflare } from "kotsubu/cloudflare";
export { Images } from "kotsubu/cloudflare";

const images = new Kotsubu(cloudflare());

export default {
  fetch: request => images.fetch(request, { origin: "https://example.com", widths: [400, 800, 1600] }),
};
```

これで `/photo.jpg?w=800` が、`https://example.com/photo.jpg` を幅800ピクセルにした画像になります。形式は、ブラウザーが表示できればAVIFかWebPです。
画像は `Images` が作るので、無料プランでも時間が足ります。`wrangler.json` に名前を書いてください。

```json
{
  "name": "images",
  "main": "index.js",
  "compatibility_date": "2026-12-01",
  "migrations": [{ "tag": "v1", "new_sqlite_classes": ["Images"] }]
}
```

独自ドメインなら、結果はCloudflareのキャッシュに残ります。変換できないファイルは、元のまま返します。ほとんどのJPEGの写真は256MiBまで、ほかは32MiBまで変換できます。[すべてのオプション](docs/serve.md) (英語) · [Cloudflareでの詳しい使い方](docs/cloudflare.md) (英語) · [無料プランで測った結果](docs/limits.md#large-pictures-on-the-free-plan) (英語)

### Node.js・Bun・Denoで

```js
import { Kotsubu } from "kotsubu";
import { listen, node } from "kotsubu/node";

const images = new Kotsubu(node());

listen(3000, request => images.fetch(request, { origin: "https://example.com", widths: [400, 800, 1600] }));
```

変換は別のスレッドで行うので、ほかのリクエストは止まりません。[結果をフォルダーに残す方法など](docs/serve.md#nodejs-bun-and-deno) (英語)

### 自分のアプリの中で

```js
app.get("/avatars/:id", c => images.fetch(c.req.raw, {
  source: () => c.env.BUCKET.get(c.req.param("id")),
  width: 96, height: 96, fit: "cover",
}));
```

この `app` はHonoのものです。`Request` を受け取って `Response` を返すものなら、どれでも同じように使えます。見てよい人が限られる画像は、[先に確かめてから](docs/serve.md#pictures-for-some-only) (英語) 渡してください。

### 今あるサイトの前で

```js
export default { fetch: request => images.fetch(request) };
```

サイトの画像が、同じアドレスのまま小さくなります。ページは書き換えなくてかまいません。[置き方と、見る人にとって変わること](docs/website.md) (英語)

### 1枚だけ

```js
const { data, contentType } = await images.convert(photo, { width: 800 });
```

これも、CloudflareならDurable Objectが、Node.jsならスレッドが変換します。その場で変換したいときは、[`convert` をそのまま呼びます](#ファイルを1つ変換する)。

### AstroとNext.jsで

Astroは、`integrations: [kotsubu()]` の1行で、`<Image>` と `<Picture>` の画像をKotsubuが作ります。ビルド時にも、リクエスト時にも使えます。[Astroでの使い方](docs/astro.md) (英語)

`next/image` は、vinextなら2行、OpenNextなら小さなファイル1つで使えます。ほかの環境では、数行のRouteを足します。[Next.jsでの使い方](docs/next.md) (英語)

### SNS用のカード

[Satori](https://github.com/vercel/satori)と組み合わせると、題とレイアウトから1200 × 630ピクセルのPNGを作れます。[Workerの全部のコードと、Node.jsの例](https://github.com/cp-20/kotsubu/blob/main/docs/cards.md)

### Webページの中で

```js
import { convert } from "kotsubu/browser";

const { data, contentType } = await convert(input.files[0], { width: 2000, format: "jpeg" });
```

アップロードする前に、写真をブラウザの中で小さくできます。変換は別のスレッドで行うので、ページは固まりません。Viteとwebpackで動き、バンドラーなしでも使えます。[使い方](docs/api.md#in-web-pages) (英語)

### ファイルを1つ変換する

```js
import { readFile, writeFile } from "node:fs/promises";
import { convert } from "kotsubu/lite";

const image = await convert(await readFile("input.gif"), {
  width: 128,
  height: 128,
});
await writeFile("thumbnail.webp", image.data);
console.log(image.width, image.height, image.frames);
```

この例では縦横比を保ち、128px四方に収まるように縮小します。小さいラスター画像は拡大しません。既定の出力はWebPで、画質は画像ごとに、きれいに見えて無駄のない値を選びます。細部まで残したいときは `quality: 90` を指定してください (WebPのファイルは約1.7倍になります)。Q100未満のWebPでは細部が失われることがあり、アニメーションでは小さな変化が省かれることもあります。`lossless: true` を指定すると、**縮小後の画素**をWebPで可逆圧縮します。縮小で失われた細部は戻りません。

Webでは、ブラウザが表示できる中で一番小さい形式をKotsubuに選ばせることもできます。写真ならAVIFなどです: `convert(input, { width: 800, accept: request.headers.get("Accept") })`。[何が選ばれるか、キャッシュに何が必要か](https://github.com/cp-20/kotsubu/blob/main/docs/api.md#the-smallest-format)

スマートフォンや多くのノートPCの画面では、CSSの1pxの幅に画素が2〜3個並んでいます。そうした画面には `dpr` を付けてください。`{ width: 400, dpr: 2 }` なら最大800画素の画像になり、画質は幅400で見たときに必要な分だけになります。写真ならファイルは約半分です。拡大して見る画像には付けないでください。[使いどころ](https://github.com/cp-20/kotsubu/blob/main/docs/api.md#dense-screens)

横長のバナーや、同じ形を並べる一覧には、切り抜きが使えます: `{ width: 1200, height: 400, fit: "cover", position: { y: 0.3 } }`。人の写真は、上寄りの `y: 0.3` にすると顔が切れにくくなります。[位置の選び方](https://github.com/cp-20/kotsubu/blob/main/docs/api.md#cut-to-a-shape)

画像が届くまでの間に何かを見せたいときは、HTMLに直接書ける小さなぼかし画像を使えます。`await placeholder(input, { width: 800 })` は、260文字以内の `data:` URLと、画像の寸法、平均の色を返します。[使い方](https://github.com/cp-20/kotsubu/blob/main/docs/api.md#placeholderinput-options) (英語)

`kotsubu/lite` と `kotsubu` は同じ関数を提供します。AVIFも扱う場合は `kotsubu` を選んでください。[形式を絞った小さいもの](#読み込む機能を選ぶ)もあります。入力は `Uint8Array`、`ArrayBuffer`、Node.jsの `Buffer`、`Blob`、バイト列の `ReadableStream` に対応します。上限はどちらも**32MiB**で、SVGは1MiB、BMPとアニメーションPNGは8MiBです。[`convert` では、ほとんどのJPEGの写真を256MiBまで](https://github.com/cp-20/kotsubu/blob/main/docs/api.md#resource-bounds) (英語) 渡せます。[8MiBまでなら、メモリは必ず足ります](https://github.com/cp-20/kotsubu/blob/main/docs/api.md#resource-bounds) (英語)。

オフラインで使う場合は、[GitHub Releases](https://github.com/cp-20/kotsubu/releases/latest)からビルド済みの `.tgz` をダウンロードし、`npm install` にファイルのパスを指定してください。

Goから使う場合は、[Go版のREADME](go/README.md)をご覧ください (`go get github.com/cp-20/kotsubu/go`、cgo不要)。

## 目的に合う関数を選ぶ

| 目的 | 関数 | 結果 |
| --- | --- | --- |
| 形式や寸法の上限を指定する | `convert(input, options)` | 元より大きくなっても指定形式に変換。変換できない場合はエラー |
| 転送量を抑える | `optimize(input, options)` | 原本、変換したもの、画素を変えずに詰め直したJPEG (JPEGの場合)、軽量化したSVG (SVGの場合) から最小のものを選択。同じサイズなら原本を優先。スクリプトを含むSVGは原本のままでは返さない |
| 変換前後の寸法を調べる | `metadata(input, bounds)` | 寸法とフレーム数。ごく小さい画像への変換と同じくらいの時間がかかる |
| 画像が届くまでの間に見せるものを作る | `placeholder(input, options)` | HTMLに書ける小さなぼかし画像、寸法、平均の色 |

```js
import { readFile } from "node:fs/promises";
import { optimize } from "kotsubu";

const bytes = await readFile("input.png");
const result = await optimize(bytes, { width: 256 });
console.log(result.action, result.contentType, result.data.byteLength);
```

画像も変換する場合は、`convert` の戻り値から `width` と `height` を取得できます。先に `metadata` を呼ぶと、同じ変換を2回行うことがあります。変化のないフレームは前のフレームにまとめるので、戻り値の `frames` は元のアニメーションより少ないことがあります。

`optimize` では、原本や軽量化したSVGが選ばれると、指定した寸法を超えたり、元の形式やメタデータが残ったりします。配信時は `result.action` と `result.contentType` を確認してください。信頼できない画像を受け取る場合は `convert` でラスター画像に変換することを推奨します。SVGの無害化には使えません。

## ファイルを小さくする、時間を短くする

| 困っていること | 変えるもの |
| --- | --- |
| 細部が消えている | `quality: 90`。WebPのファイルは約1.7倍の大きさになる |
| ファイルが大きい | `effort: "small"` なら同じ見た目で1〜3%小さくなり、時間は延びる。AVIFの写真は約10%小さくなるが、時間は最大で約25倍になる。または `quality` を50などに下げる |
| Workersの無料プランの10ミリ秒より長く使える | `effort: "balanced"`。`accept` でAVIFになる画像と、`optimize` で小さくなるJPEGが増える |
| アニメーションを一覧で静止画として見せたい | `frame: 0`。最初のコマだけを読むので速く、多くがWorkersの無料プランの10ミリ秒に入る |
| 変換に時間がかかる | `width` か `height` を小さくする |
| 画素を変えたくない | WebPで `lossless: true`。写真は約10倍の大きさになる |

それぞれの働きと代償は、[APIの説明](docs/api.md#which-option-to-change) (英語) にあります。

## Workerの中で `convert` を呼ぶ

送られてきたファイルを変換するときや、自分で全部を組み立てたいときの使い方です。Wranglerは `workerd` 向けのエントリーポイントを選び、コンパイル済みのWasmを読み込みます。Node.js互換フラグを有効にする必要はありません。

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

`accept` か `format: "avif"` を使うなら、AVIFを書き出せるエントリーポイントで `warmUp({ format: "avif" })` と呼んでください。起動の時間が約6ms延びる代わりに、最初のAVIFが早くできます。

[Workerの実装例](examples/worker)にはエラー処理も含めています。`request.body` はそのまま渡せます。`arrayBuffer()` で読む必要はありません。ファイル全体を受信してから、リクエストを処理するスレッドで変換します。大きな画像や長いアニメーションでは、無料プランの[CPU時間の上限](https://developers.cloudflare.com/workers/platform/limits/#cpu-time)の10msを超えることがあります。そのときは[`new Kotsubu(cloudflare())`](#cloudflare-workersで)を使ってください。これにも `convert` があります。

## 読み込む機能を選ぶ

**ほとんどの人は `kotsubu` のままでかまいません。** Workerの上限は、どのプランでもgzip前で64 MiBです。ただしWorkerには、使わない形式も含めて、インポートしたものがすべて入ります。小さくしたいときのために、形式の少ないものが2つあります。

| インポート | 読み込み | 書き出し | Workerの大きさ (gzip後) |
| --- | --- | --- | ---: |
| `kotsubu/lite` | JPEG、PNG、GIF、WebP、TIFF、SVG | WebP、JPEG、PNG。`optimize` ではSVGの軽量化もできる | 600 KB |
| `kotsubu` | liteの対応形式とAVIF | liteの対応形式とAVIF | 910 KB |
| `kotsubu/custom` | 選んだ形式 | 選んだ形式 | 313 KB (JPEGとPNGからWebPの場合) |

変換した結果は、どれを使っても同じファイルになります。BMPはどれでも読み込めます。GIF、PNG、WebPはアニメーションにも対応しています。形式ごとに制約があり、たとえば複数フレームの画像は静止画のJPEGに変換できません。

`kotsubu/custom` では、形式を1つずつ選んで組み合わせます。

```js
import { Kotsubu } from "kotsubu/custom";
import jpeg from "kotsubu/read/jpeg";
import png from "kotsubu/read/png";
import webp from "kotsubu/write/webp";

const images = new Kotsubu({ formats: [jpeg, png, webp] });
const small = await images.convert(photo);
```

どれにも、その形式を持つクラス `Kotsubu` があります。`kotsubu/cloudflare` の `Images` も同じ形式を使うので、`import { Kotsubu } from "kotsubu/lite";` のように1語を替えるだけです。

選べる形式とその大きさは、[APIリファレンス](docs/api.md#choose-the-formats)にあります。`wrangler deploy --dry-run` でアプリ全体のサイズを確認し、[Workerの上限](https://developers.cloudflare.com/workers/platform/limits/#worker-size) (どのプランでも、gzip前で64 MiB) と比較してください。

Node.js 22.19以降のESM、またはWranglerでバンドルするモジュールWorkerで使用できます。形式ごとの制限、ストリーム処理、エラーコードは[APIリファレンス](docs/api.md)を参照してください。

## 珍しいファイルや壊れたファイル

- 規格どおりのファイルは、その変換で[保証している上限](docs/api.md#resource-bounds) (英語) までなら変換できることを目指しています。たとえばJPEGの写真なら、約5,000万画素からサムネイルを作れます。変換できないものがあれば、[お知らせください](https://github.com/cp-20/kotsubu/issues)。
- 壊れたファイルは、エラーになるか、正しくない絵になることがあります。その場合も、KotsubuのCのコードがメモリの範囲の外を読み書きしないように作っています。

これを、ランダムに作ったファイルと壊れたファイル、合わせて数百万個で試しています。Cのコードの大部分には、2つ目の点と、変換に必要なメモリ、ファイルを読む処理の多くの部分について、計算機で検査した証明もあります。この証明は、0.6.0のコードですべて通りました。そのあとに[変えた関数](docs/correctness.md#which-code-the-proofs-are-about) (英語) も多くあり、それらは証明し直していません。変換全体の証明はありません。AVIFの処理にも、証明はありません。何を証明し、何をテストだけで確かめたかは、[こちら](docs/correctness.md) (英語) にあります。

## 性能

[![Kotsubuとwasm-image-optimizationの速度、メモリ、ファイルサイズ](https://raw.githubusercontent.com/cp-20/kotsubu/main/docs/comparison.svg)](https://cp-20.github.io/kotsubu/)

元の画像の形式ごとの違いは次のとおりです。

| | 全体 | JPEG | PNG | WebP | AVIF | GIF | SVG |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 速度 | **9.7×** | 13× | 7.9× | 7.0× | 6.8× | 114× | 9.3× |
| メモリ | **−76%** | −80% | −76% | −76% | −60% | −92% | −76% |
| 同じ見た目でのファイルサイズ | **−18%** | −14% | −21% | −19% | – | −16% | −44% |

Kotsubu 0.17.0とwasm-image-optimization 2.0.15を、公開画像1,649枚で比べました。変換後は360×360ピクセル以内のWebPです。Kotsubuの画質は指定せず、ファイルサイズは同じ見た目 (SSIMULACRA2の点が同じ) になるファイルどうしで比べました。ふつうの画像にかかるCPU時間は、360×360ピクセル以内で7.1ms (wasm-image-optimizationは73ms)、1000×1000ピクセル以内で12ms (同320ms) です。

AVIFの写真、画素数の多い写真、長いアニメーションには、無料枠より長い時間がかかります。Workers Freeが1リクエストに許す10msに収まるのは、見積もりで66%、wasm-image-optimizationでは7%です。`accept`でAVIFも使うと54%が収まり、静止画のファイルは、同じ見た目になるwasm-image-optimizationのWebPより、ふつう26%小さくなります。wasm-image-optimizationでAVIFを作ると394msかかります。どんな画像が収まるかは、[こちら](docs/limits.md) (英語) にまとめています。[`cloudflare()`](#cloudflare-workersで)なら、無料枠でも時間に余裕のあるDurable Objectで変換するので、収まる必要はありません。

[サーバーでは、sharpやFFmpegの5.5倍の速さ](https://cp-20.github.io/kotsubu/compare.html)です。このページには、ほかのランタイムでの時間と、sharpやFFmpegの方が良い場合も載せています。

[ベンチマーク](https://cp-20.github.io/kotsubu/numbers.html)では、すべての画像の数字を見られます。[自分で測ることもできます](bench/README.md)。

## ライセンス

新規コードは[MIT](LICENSE)です。同梱のコーデック、フォント、改変元のコードにはそれぞれのライセンスが適用されます。[依存物の一覧](docs/third-party.md)とnpmパッケージ内の `dist/THIRD_PARTY.txt` を参照してください。
