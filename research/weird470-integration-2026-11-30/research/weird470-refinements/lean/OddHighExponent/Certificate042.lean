import OddHighExponent.Certificate041

namespace OddHighExponent
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk336 : Certificate := (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (P (P (P D D) (E (J 89 D) D)) D) D)) D) D) D)) (E (P (P (P (P (P (P D (E D D)) D) (E (P (P (P D D) (E (J 91 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 93 D) D)) D) D) (E (J 101 D) D)) D) (E (J 107 D) D)) D) D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (P (P (P (P (P D (E (J 91 D) D)) D) D) (E (J 99 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 101 D) D)) D) D) (E (J 111 D) D)) D) (E (J 117 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 105 D) D)) D) D) (E (J 115 D) D)) D) (E (J 123 D) D)) D) D) (E (J 141 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P (P D D) D) (E (J 99 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P D D) D) D) (E (J 105 D) D)) D) D) (E (J 115 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 103 D) D)) D) (E (J 107 D) D)) D) D) D) (E (J 119 D) D)) D) D) (E (J 131 D) D)) D) (E (J 143 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 107 D) D)) D) (E (J 111 D) D)) D) D) D) (E (J 125 D) D)) D) D) (E (J 139 D) D)) D) (E (J 151 D) D)) D) D) (E (J 179 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 115 D) D)) (E (J 117 D) D)) D) (E (J 123 D) D)) D) D) D) (E (J 139 D) D)) D) D) (E (J 157 D) D)) D) (E (J 173 D) D)) D) D) (E (J 209 D) D)) (E (J 227 D) D)) D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk336 : (State.search 539 684 61 4).Closed :=
  checkCertificate_sound cert_chunk336 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk337 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D D) D) D) (E (J 105 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 101 D) D)) D) D) D) (E (J 113 D) D)) D) D) (E (J 123 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 109 D) D)) D) (E (J 113 D) D)) D) D) D) (E (J 127 D) D)) D) D) (E (J 141 D) D)) D) (E (J 155 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 111 D) D)) (E (J 113 D) D)) D) (E (J 119 D) D)) D) D) D) (E (J 133 D) D)) D) D) (E (J 149 D) D)) D) (E (J 165 D) D)) D) D) (E (J 197 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 123 D) D)) (E (J 125 D) D)) D) (E (J 131 D) D)) D) D) D) (E (J 151 D) D)) D) D) (E (J 171 D) D)) D) (E (J 191 D) D)) D) D) (E (J 237 D) D)) (E (J 261 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 141 D) D)) D) (E (J 149 D) D)) (E (J 153 D) D)) D) (E (J 163 D) D)) D) D) D) (E (J 191 D) D)) D) D) (E (J 227 D) D)) D) (E (J 263 D) D)) D) D) (E (J 361 D) D)) (E (J 419 D) D)) D) (E (J 641 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk337 : (State.search 31801 41040 61 3).Closed :=
  checkCertificate_sound cert_chunk337 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk338 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (P (P (P (P (P D D) (E (J 107 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 111 D) D)) D) (E (J 117 D) D)) D) D) D) (E (J 131 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 117 D) D)) (E (J 119 D) D)) D) (E (J 125 D) D)) D) D) D) (E (J 143 D) D)) D) D) (E (J 161 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 133 D) D)) (E (J 137 D) D)) D) (E (J 145 D) D)) D) D) D) (E (J 167 D) D)) D) D) (E (J 193 D) D)) D) (E (J 219 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 133 D) D)) D) (E (J 141 D) D)) (E (J 145 D) D)) D) (E (J 153 D) D)) D) D) D) (E (J 179 D) D)) D) D) (E (J 209 D) D)) D) (E (J 239 D) D)) D) D) (E (J 317 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 147 D) D)) (E (J 151 D) D)) D) (E (J 159 D) D)) (E (J 163 D) D)) D) (E (J 175 D) D)) D) D) D) (E (J 209 D) D)) D) D) (E (J 253 D) D)) D) (E (J 297 D) D)) D) D) (E (J 429 D) D)) (E (J 513 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk338 : (State.search 28567 36936 67 3).Closed :=
  checkCertificate_sound cert_chunk338 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk339 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) D) (E (P (P (P (P (P (P (P D (E (J 131 D) D)) (E (J 135 D) D)) D) (E (J 143 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 147 D) D)) (E (J 151 D) D)) D) (E (J 163 D) D)) D) D) D) (E (J 191 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 153 D) D)) D) (E (J 163 D) D)) (E (J 167 D) D)) D) (E (J 179 D) D)) D) D) D) (E (J 215 D) D)) D) D) (E (J 261 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 177 D) D)) (E (J 183 D) D)) D) (E (J 195 D) D)) (E (J 203 D) D)) D) (E (J 221 D) D)) D) D) D) (E (J 277 D) D)) D) D) (E (J 357 D) D)) D) (E (J 453 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 189 D) D)) (E (J 195 D) D)) D) (E (J 211 D) D)) (E (J 219 D) D)) D) (E (J 241 D) D)) D) D) D) (E (J 309 D) D)) D) D) (E (J 413 D) D)) D) (E (J 549 D) D)) D) D) (E (J 1259 D) D)) D)) D) (E (J 73 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 209 D) D)) D) (E (J 225 D) D)) (E (J 233 D) D)) D) (E (J 255 D) D)) (E (J 269 D) D)) D) (E (J 301 D) D)) D) D) D) (E (J 417 D) D)) D) D) (E (J 627 D) D)) D) (E (J 1007 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk339 : (State.search 25333 32832 67 3).Closed :=
  checkCertificate_sound cert_chunk339 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk340 : Certificate := (P (P (P (P (P (P (P (S (State.search 539 684 61 4) chunk336) (E (S (State.search 31801 41040 61 3) chunk337) D)) D) D) (E (P (P (P (P (P (P (S (State.search 28567 36936 67 3) chunk338) D) D) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 187 D) D)) (E (J 193 D) D)) D) (E (J 207 D) D)) (E (J 215 D) D)) D) (E (J 235 D) D)) D) D) D) (E (J 301 D) D)) D) D) (E (J 397 D) D)) D) (E (J 523 D) D)) D) D) (E (J 1135 D) D)) (E (J 1997 D) D)) D)) D)) (E (J 71 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 195 D) D)) D) (E (J 207 D) D)) (E (J 215 D) D)) D) (E (J 233 D) D)) (E (J 245 D) D)) D) (E (J 271 D) D)) D) D) D) (E (J 361 D) D)) D) D) (E (J 509 D) D)) D) (E (J 733 D) D)) D) D) (E (J 2987 D) D))) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (S (State.search 25333 32832 67 3) chunk339) D) D) (E (J 81 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 301 D) D)) D) (E (J 333 D) D)) (E (J 353 D) D)) D) (E (J 405 D) D)) (E (J 439 D) D)) D) (E (J 535 D) D)) D) D) D) (E (J 1049 D) D)) D) D) (E (J 6683 D) D))) D)) (E (J 85 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 361 D) D)) D) (E (J 409 D) D)) (E (J 439 D) D)) D) (E (J 521 D) D)) (E (J 579 D) D)) D) (E (J 755 D) D)) D) D) D) (E (J 2463 D) D)) D)) D)) D) D) (E (J 101 (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 1131 D) D)) D) (E (J 1779 D) D)) (E (J 2551 D) D)) D) (E (J 30983 D) D))) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk340 : (State.search 539 684 47 4).Closed :=
  checkCertificate_sound cert_chunk340 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk341 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 153 D) D)) (E (J 157 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 177 D) D)) (E (J 183 D) D)) D) (E (J 199 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 193 D) D)) D) (E (J 207 D) D)) (E (J 215 D) D)) D) (E (J 237 D) D)) D) D) D) (E (J 303 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 211 D) D)) (E (J 219 D) D)) D) (E (J 237 D) D)) (E (J 249 D) D)) D) (E (J 277 D) D)) D) D) D) (E (J 371 D) D)) D) D) (E (J 527 D) D)) D) D)) D) D) (E (J 77 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 247 D) D)) D) (E (J 269 D) D)) (E (J 281 D) D)) D) (E (J 313 D) D)) (E (J 333 D) D)) D) (E (J 385 D) D)) D) D) D) (E (J 597 D) D)) D) D) (E (J 1151 D) D)) D) (E (J 3763 D) D))) D)) (E (J 79 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 273 D) D)) D) (E (J 299 D) D)) (E (J 315 D) D)) D) (E (J 357 D) D)) (E (J 383 D) D)) D) (E (J 453 D) D)) D) D) D) (E (J 775 D) D)) D) D) (E (J 2049 D) D)) D)) D)) D) (E (J 85 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 353 D) D)) D) (E (J 399 D) D)) (E (J 429 D) D)) D) (E (J 507 D) D)) (E (J 561 D) D)) D) (E (J 725 D) D)) D) D) D) (E (J 2165 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk341 : (State.search 23177 30096 67 3).Closed :=
  checkCertificate_sound cert_chunk341 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk342 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D (E (J 171 D) D)) D)) D) (E (P (P (P (P D D) (E (J 183 D) D)) (E (J 191 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 205 D) D)) D) (E (J 221 D) D)) (E (J 231 D) D)) D) (E (J 255 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 235 D) D)) (E (J 245 D) D)) D) (E (J 269 D) D)) (E (J 285 D) D)) D) (E (J 321 D) D)) D) D) D) (E (J 455 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 275 D) D)) (E (J 289 D) D)) D) (E (J 321 D) D)) (E (J 343 D) D)) D) (E (J 399 D) D)) D) D) D) (E (J 629 D) D)) D) D) (E (J 1269 D) D)) D) D)) D) D) (E (J 83 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 341 D) D)) D) (E (J 383 D) D)) (E (J 411 D) D)) D) (E (J 481 D) D)) (E (J 531 D) D)) D) (E (J 675 D) D)) D) D) D) (E (J 1775 D) D)) D) D)) D)) (E (J 87 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 393 D) D)) D) (E (J 449 D) D)) (E (J 487 D) D)) D) (E (J 589 D) D)) (E (J 665 D) D)) D) (E (J 909 D) D)) D) D) D) (E (J 5475 D) D))) D)) D) (E (J 93 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 583 D) D)) D) (E (J 717 D) D)) (E (J 817 D) D)) D) (E (J 1155 D) D)) (E (J 1481 D) D)) D) (E (J 3695 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk342 : (State.search 22099 28728 67 3).Closed :=
  checkCertificate_sound cert_chunk342 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk343 : Certificate := (P (P (P (P (P (S (State.search 539 684 47 4) chunk340) D) (E (P (P (P (P (P (P (P (P (P (P (P (S (State.search 23177 30096 67 3) chunk341) D) D) (E (J 97 (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 725 D) D)) D) (E (J 945 D) D)) (E (J 1127 D) D)) D) (E (J 1895 D) D)) (E (J 2963 D) D)) D)) D)) (E (J 103 (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 1201 D) D)) D) (E (J 1957 D) D)) (E (J 2935 D) D)) D)) D)) D) D) (E (J 127 D) D)) D) D) (E (J 183 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 22099 28728 67 3) chunk342) D) D) (E (J 109 (P (P (P (P (P (P D D) D) D) D) (E (J 3689 D) D)) D)) D)) (E (J 115 (P (P (P (P D D) D) D) D)) D)) D) D) (E (J 149 D) D)) D) D) (E (J 231 D) D)) D) (E (J 423 D) D)) D)) D) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D (E (J 275 D) D)) D) (E (J 307 D) D)) D)) D) (E (P (P (P (P (P D (E (J 311 D) D)) D) (E (J 349 D) D)) (E (J 375 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 405 D) D)) (E (J 435 D) D)) D) (E (J 515 D) D)) (E (J 573 D) D)) D) (E (J 745 D) D)) D) D) D) D)) D) D) (E (J 91 (P (P (P (P (P (P (P (P (P (P (P D (E (J 503 D) D)) D) (E (J 601 D) D)) (E (J 669 D) D)) D) (E (J 881 D) D)) (E (J 1059 D) D)) D) (E (J 1855 D) D)) D) D)) D)) D) (E (J 97 (P (P (P (P (P (P (P (P (P D D) (E (J 723 D) D)) D) (E (J 943 D) D)) (E (J 1123 D) D)) D) (E (J 1883 D) D)) (E (J 2937 D) D)) D)) D)) D) D) (E (J 107 (P (P (P (P (P (P D D) D) D) (E (J 2815 D) D)) D) (E (J 29989 D) D))) D)) (E (J 113 (P (P (P D D) D) D)) D)) D) (E (J 125 D) D)) D) D) (E (J 153 D) D)) (E (J 167 D) D)) D) D) (E (J 243 D) D)) D) D) (E (J 581 D) D)) D)) (E (J 43 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk343 : (State.search 539 684 37 4).Closed :=
  checkCertificate_sound cert_chunk343 _ (by decide +kernel)

end OddHighExponent
