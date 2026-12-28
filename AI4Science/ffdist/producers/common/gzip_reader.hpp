// Strict single-member gzip reader. Rejects truncation, CRC failure, trailing
// compressed bytes and additional members; no proof logic is shared with
// producer.
#include <cstdio>
#include <stdexcept>
#include <zlib.h>
class GzipReader {
  FILE *f;
  z_stream z{};
  unsigned char input[65536], output[65536];
  size_t pos = 0, length = 0;
  bool done = false;

public:
  explicit GzipReader(const char *path) {
    f = fopen(path, "rb");
    if (!f)
      throw std::runtime_error("open gzip");
    if (inflateInit2(&z, 31) != Z_OK)
      throw std::runtime_error("inflate init");
  }
  ~GzipReader() {
    inflateEnd(&z);
    fclose(f);
  }
  int get() {
    while (pos == length) {
      if (done)
        return EOF;
      z.next_out = output;
      z.avail_out = sizeof(output);
      do {
        if (!z.avail_in) {
          size_t n = fread(input, 1, sizeof(input), f);
          if (!n)
            throw std::runtime_error("truncated gzip or read error");
          z.next_in = input;
          z.avail_in = n;
        }
        int rc = inflate(&z, Z_NO_FLUSH);
        if (rc == Z_STREAM_END) {
          if (z.avail_in || fgetc(f) != EOF || ferror(f))
            throw std::runtime_error("trailing compressed data/member");
          done = true;
          break;
        }
        if (rc != Z_OK)
          throw std::runtime_error("invalid gzip/CRC");
      } while (z.avail_out == sizeof(output));
      pos = 0;
      length = sizeof(output) - z.avail_out;
    }
    return output[pos++];
  }
};
