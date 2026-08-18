// Build script for both the extension host and the webview bundle.
const esbuild = require('esbuild');

const watch = process.argv.includes('--watch');
const production = process.argv.includes('--production');

const common = {
  bundle: true,
  sourcemap: !production,
  minify: production,
  logLevel: 'info',
};

const extensionBuild = {
  ...common,
  entryPoints: ['src/extension.ts'],
  outfile: 'out/extension.js',
  platform: 'node',
  target: 'node18',
  format: 'cjs',
  external: ['vscode'],
};

const webviewBuild = {
  ...common,
  entryPoints: ['webview-src/main.ts'],
  outfile: 'media/webview.js',
  platform: 'browser',
  target: 'es2020',
  format: 'iife',
};

async function run() {
  if (watch) {
    const ext = await esbuild.context(extensionBuild);
    const web = await esbuild.context(webviewBuild);
    await Promise.all([ext.watch(), web.watch()]);
    console.log('watching...');
  } else {
    await Promise.all([esbuild.build(extensionBuild), esbuild.build(webviewBuild)]);
  }
}

run().catch((e) => {
  console.error(e);
  process.exit(1);
});
