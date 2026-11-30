import OddHighExponent.Certificate032

namespace OddHighExponent
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk264 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 133 D) D)) D) D)) D) D) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 145 D) D)) (E (J 147 D) D)) D) D) (E (J 155 D) D)) D) (E (J 159 (P D D)) D)) D) D) D) D) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 151 D) D)) (E (J 153 D) D)) D) D) (E (J 163 D) D)) D) (E (J 169 D) D)) D) D) D) D) D) D) (E (J 201 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 155 D) D)) (E (J 157 (P D D)) D)) D) D) (E (J 167 D) D)) D) (E (J 173 D) D)) D) D) D) D) D) D) (E (J 209 D) D)) D) (E (J 225 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 153 D) D)) D) D) D) D) (E (J 165 D) D)) (E (J 167 D) D)) D) D) (E (J 177 D) D)) D) (E (J 185 D) D)) D) D) D) D) D) D) (E (J 227 D) D)) D) (E (J 245 D) D)) (E (J 255 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 155 D) D)) (E (J 157 D) D)) D) D) D) D) (E (J 171 D) D)) (E (J 173 D) D)) D) D) (E (J 183 D) D)) D) (E (J 193 D) D)) D) D) D) D) D) D) (E (J 237 D) D)) D) (E (J 255 D) D)) (E (J 267 D) D)) D) (E (J 297 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk264 : (State.search 1547 2016 101 3).Closed :=
  checkCertificate_sound cert_chunk264 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk265 : Certificate := (P (P (P (P (P (P (P (P (P (S (State.search 1547 2016 101 3) chunk264) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 159 D) D)) D) D) (E (J 165 D) D)) (E (J 167 D) D)) D) D) D) D) (E (J 183 D) D)) (E (J 187 D) D)) D) D) (E (J 199 D) D)) D) (E (J 209 D) D)) D) D) D) D) D) D) (E (J 261 D) D)) D) (E (J 285 D) D)) (E (J 301 D) D)) D) (E (J 337 D) D)) (E (J 359 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 173 D) D)) D) (E (J 179 D) D)) D) D) (E (J 187 D) D)) D) D) (E (J 195 D) D)) (E (J 199 D) D)) D) D) D) D) (E (J 219 D) D)) (E (J 225 D) D)) D) D) (E (J 243 D) D)) D) (E (J 259 D) D)) D) D) D) D) D) D) (E (J 345 D) D)) D) (E (J 387 D) D)) (E (J 415 D) D)) D) (E (J 487 D) D)) (E (J 537 D) D)) D) (E (J 687 D) D)) D) D) D) D)) D) D) (E (J 91 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 185 D) D)) (E (J 187 D) D)) D) D) (E (J 193 D) D)) D) D) (E (J 203 D) D)) D) (E (J 209 D) D)) D) D) (E (J 219 D) D)) D) D) (E (J 231 D) D)) (E (J 237 D) D)) D) D) D) D) (E (J 267 D) D)) (E (J 275 D) D)) D) D) (E (J 303 D) D)) D) (E (J 325 D) D)) D) D) D) D) D) D) (E (J 477 D) D)) D) (E (J 563 D) D)) (E (J 623 D) D)) D) (E (J 801 D) D)) (E (J 947 D) D)) D) (E (J 1535 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk265 : (State.search 1547 2016 83 3).Closed :=
  checkCertificate_sound cert_chunk265 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk266 : Certificate := (P (P (P (P (P (S (State.search 1547 2016 83 3) chunk265) D) (E (J 95 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 195 D) D)) (E (J 197 D) D)) D) D) D) D) (E (J 209 D) D)) (E (J 211 D) D)) D) D) (E (J 219 D) D)) D) D) (E (J 231 D) D)) D) (E (J 239 D) D)) D) D) (E (J 253 D) D)) D) D) (E (J 269 D) D)) (E (J 277 D) D)) D) D) D) D) (E (J 319 D) D)) (E (J 329 D) D)) D) D) (E (J 369 D) D)) D) (E (J 405 D) D)) D) D) D) D) D) D) (E (J 669 D) D)) D) (E (J 851 D) D)) (E (J 997 D) D)) D) (E (J 1553 D) D)) (E (J 2205 D) D)) D) (E (J 20401 D) D))) D)) D) D) (E (J 107 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 219 D) D)) D) D) D) D) D) (E (J 233 D) D)) (E (J 237 D) D)) D) (E (J 243 D) D)) (E (J 247 D) D)) D) D) D) D) (E (J 265 D) D)) (E (J 269 D) D)) D) D) (E (J 283 (P D D)) D)) D) D) (E (J 301 D) D)) D) (E (J 315 D) D)) D) D) (E (J 341 D) D)) D) D) (E (J 373 D) D)) (E (J 385 D) D)) D) D) D) D) (E (J 473 D) D)) (E (J 499 D) D)) D) D) (E (J 597 D) D)) D) (E (J 697 D) D)) D) D) D) D) D) D) (E (J 2137 D) D)) D) (E (J 6841 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk266 : (State.search 1547 2016 73 3).Closed :=
  checkCertificate_sound cert_chunk266 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk267 : Certificate := (P (P (P (S (State.search 1547 2016 73 3) chunk266) (E (J 111 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 225 D) D)) D) D) D) D) D) (E (J 239 D) D)) D) D) D) D) D) (E (J 257 D) D)) (E (J 261 D) D)) D) (E (J 267 D) D)) (E (J 271 D) D)) D) D) D) D) (E (J 295 D) D)) (E (J 301 D) D)) D) D) (E (J 319 D) D)) D) D) (E (J 341 D) D)) D) (E (J 359 D) D)) D) D) (E (J 391 D) D)) D) D) (E (J 435 D) D)) (E (J 453 D) D)) D) D) D) D) (E (J 577 D) D)) (E (J 615 D) D)) D) D) (E (J 773 D) D)) D) (E (J 947 D) D)) D) D) D) D) D) D) (E (J 11437 D) D))) D)) D) (E (J 123 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 255 D) D)) (E (J 257 D) D)) D) D) (E (J 263 D) D)) D) (E (J 269 D) D)) (E (J 271 D) D)) D) (E (J 277 D) D)) D) D) D) D) D) (E (J 299 D) D)) D) D) D) D) D) (E (J 327 D) D)) (E (J 333 D) D)) D) (E (J 345 D) D)) (E (J 351 D) D)) D) D) D) D) (E (J 391 D) D)) (E (J 399 D) D)) D) D) (E (J 433 D) D)) D) D) (E (J 475 D) D)) D) (E (J 511 D) D)) D) D) (E (J 581 D) D)) D) D) (E (J 681 D) D)) (E (J 725 D) D)) D) D) D) D) (E (J 1109 D) D)) (E (J 1255 D) D)) D) D) (E (J 2151 D) D)) D) (E (J 4423 D) D)) D)) (E (J 125 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk267 : (State.search 1547 2016 67 3).Closed :=
  checkCertificate_sound cert_chunk267 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk268 : Certificate := (P (P (P (P (S (State.search 1547 2016 67 3) chunk267) D) D) (E (J 149 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 311 D) D)) D) D) D) D) (E (J 323 D) D)) (E (J 325 D) D)) D) (E (J 331 D) D)) D) D) (E (J 339 D) D)) (E (J 343 D) D)) D) D) (E (J 353 D) D)) D) D) (E (J 365 D) D)) D) D) (E (J 377 D) D)) D) D) D) D) (E (J 403 D) D)) (E (J 407 D) D)) D) D) (E (J 427 D) D)) D) (E (J 441 D) D)) (E (J 449 D) D)) D) (E (J 465 D) D)) D) D) D) D) D) (E (J 527 D) D)) D) D) D) D) D) (E (J 621 D) D)) (E (J 641 D) D)) D) (E (J 687 D) D)) (E (J 713 D) D)) D) D) D) D) (E (J 897 D) D)) (E (J 949 D) D)) D) D) (E (J 1163 D) D)) D) D) (E (J 1529 D) D)) D) (E (J 1969 D) D)) D) D) (E (J 3641 D) D)) D) D) (E (J 43305 D) D))) (E (J 155 D) D))) (E (J 163 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 375 D) D)) D) D) D) D) (E (J 391 D) D)) (E (J 395 D) D)) D) (E (J 403 D) D)) D) D) (E (J 417 D) D)) (E (J 423 D) D)) D) D) (E (J 437 D) D)) D) D) (E (J 455 D) D)) D) D) (E (J 475 D) D)) D) D) D) D) (E (J 515 D) D)) (E (J 525 D) D)) D) D) (E (J 557 D) D)) D) (E (J 581 D) D)) (E (J 595 D) D)) D) (E (J 623 D) D)) D) D) D) D) D) (E (J 741 D) D)) D) D) D) D) D) (E (J 939 D) D)) (E (J 985 D) D)) D) (E (J 1099 D) D)) (E (J 1169 D) D)) D) D) D) D) (E (J 1761 D) D)) (E (J 1975 D) D)) D) D) (E (J 3189 D) D)) D) D) (E (J 9345 D) D)) D)) (E (J 171 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk268 : (State.search 1547 2016 59 3).Closed :=
  checkCertificate_sound cert_chunk268 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk269 : Certificate := (P (P (P (P (P (P (P (P D D) D) (E (P (P (P D (E (P D D) D)) D) D) D)) D) (E (P (P (P (P (P (P D D) (E (P (P (P D (E (J 61 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 69 D) D)) (E (J 73 D) D)) D) D) (E (J 85 D) D)) D) D) D)) D) D)) (E (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D (E (J 63 D) D)) (E (J 67 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (J 75 D) D)) (E (J 79 D) D)) D) D) (E (J 93 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 73 D) D)) D) (E (J 79 D) D)) D) D) (E (J 89 D) D)) (E (J 93 D) D)) D) D) (E (J 113 D) D)) D) D) (E (J 155 D) D)) D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (P (P D D) (E (J 67 D) D)) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 69 D) D)) D) D) (E (J 77 D) D)) (E (J 81 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 77 D) D)) D) (E (J 83 D) D)) D) D) (E (J 93 (P D D)) D)) (E (J 99 D) D)) D) D) (E (J 123 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 81 D) D)) D) D) (E (J 87 D) D)) (E (J 91 D) D)) D) (E (J 99 D) D)) D) D) (E (J 115 D) D)) (E (J 123 D) D)) D) D) (E (J 161 D) D)) D) D) (E (J 259 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 85 D) D)) D) (E (J 89 D) D)) D) D) (E (J 97 D) D)) (E (J 101 D) D)) D) (E (J 111 D) D)) D) D) (E (J 133 D) D)) (E (J 143 D) D)) D) D) (E (J 195 D) D)) D) D) (E (J 363 D) D)) D) (E (J 1237 D) D)) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk269 : (State.search 1183 1464 37 4).Closed :=
  checkCertificate_sound cert_chunk269 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk270 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D (E (J 77 D) D)) (E (J 79 D) D)) D) (E (J 85 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P D D) (E (J 81 D) D)) (E (J 83 D) D)) D) (E (J 89 D) D)) D) D) (E (J 103 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 87 D) D)) D) D) (E (J 95 D) D)) (E (J 99 D) D)) D) (E (J 107 D) D)) D) D) (E (J 127 D) D)) (E (J 137 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 93 D) D)) D) D) (E (J 101 D) D)) D) (E (J 109 D) D)) D) D) (E (J 123 D) D)) (E (J 129 D) D)) D) (E (J 143 D) D)) D) D) (E (J 181 D) D)) (E (J 201 D) D)) D) D) (E (J 325 D) D)) D) D) D)) D) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 105 D) D)) D) D) D) (E (J 115 D) D)) D) D) (E (J 127 D) D)) D) (E (J 137 D) D)) D) D) (E (J 161 D) D)) (E (J 171 D) D)) D) (E (J 199 D) D)) D) D) (E (J 281 D) D)) (E (J 331 D) D)) D) D) (E (J 883 D) D)) D)) D)) (E (J 51 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 109 D) D)) (E (J 113 D) D)) D) (E (J 117 D) D)) D) D) D) (E (J 133 D) D)) D) D) (E (J 147 D) D)) D) (E (J 163 D) D)) D) D) (E (J 195 D) D)) (E (J 211 D) D)) D) (E (J 255 D) D)) D) D) (E (J 407 D) D)) (E (J 523 D) D)) D) D) (E (J 40223 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk270 : (State.search 36673 46848 41 3).Closed :=
  checkCertificate_sound cert_chunk270 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk271 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D (E (J 77 D) D)) D)) D) (E (P (P (P (P D D) (E (J 81 D) D)) (E (J 83 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 85 D) D)) D) D) (E (J 93 D) D)) (E (J 95 D) D)) D) (E (J 103 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 89 D) D)) D) D) (E (J 97 D) D)) (E (J 101 D) D)) D) (E (J 111 D) D)) D) D) (E (J 131 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 93 D) D)) D) D) (E (J 99 D) D)) D) (E (J 105 D) D)) D) D) (E (J 119 D) D)) (E (J 125 D) D)) D) (E (J 139 D) D)) D) D) (E (J 175 D) D)) (E (J 193 D) D)) D) D) D)) D) D) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D (E D D)) D)) D) (E (J 107 D) D)) D) D) D) (E (J 119 D) D)) D) D) (E (J 131 D) D)) D) (E (J 141 D) D)) D) D) (E (J 167 D) D)) (E (J 177 D) D)) D) (E (J 209 D) D)) D) D) (E (J 299 D) D)) (E (J 357 D) D)) D) D) (E (J 1091 D) D)) D)) D)) D) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 117 D) D)) (E (J 119 D) D)) D) (E (J 125 D) D)) (E (J 127 D) D)) D) (E (J 135 D) D)) D) D) D) (E (J 153 D) D)) D) D) (E (J 175 D) D)) D) (E (J 195 D) D)) D) D) (E (J 245 D) D)) (E (J 271 D) D)) D) (E (J 349 D) D)) D) D) (E (J 707 D) D)) (E (J 1155 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk271 : (State.search 34307 43920 43 3).Closed :=
  checkCertificate_sound cert_chunk271 _ (by decide +kernel)

end OddHighExponent
