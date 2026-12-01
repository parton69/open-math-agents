import OddValuation17.Certificate059

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk480 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (P (P (P (P (P D (E (J 139 D) D)) D) D) (E (J 145 D) D)) D) D)) D) D) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 157 D) D)) (E (J 161 D) D)) D) D) (E (J 169 D) D)) D) (E (J 177 D) D)) D) D) D) D) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 153 D) D)) D) D) D) D) (E (J 167 D) D)) (E (J 169 D) D)) D) D) (E (J 179 D) D)) D) (E (J 187 D) D)) D) D) D) D) D) D) (E (J 229 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 155 D) D)) (E (J 159 D) D)) D) D) D) D) (E (J 171 D) D)) (E (J 175 D) D)) D) D) (E (J 185 D) D)) D) (E (J 193 D) D)) D) D) D) D) D) D) (E (J 239 D) D)) D) (E (J 259 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk480 : (State.search 14375 18744 107 3).Closed :=
  checkCertificate_sound cert_chunk480 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk481 : Certificate := (P (P (P (S (State.search 14375 18744 107 3) chunk480) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 159 D) D)) D) D) (E (J 165 D) D)) (E (J 167 D) D)) D) D) D) D) (E (J 183 D) D)) (E (J 185 D) D)) D) D) (E (J 199 D) D)) D) (E (J 209 D) D)) D) D) D) D) D) D) (E (J 261 D) D)) D) (E (J 285 D) D)) (E (J 299 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 163 D) D)) D) D) (E (J 171 D) D)) (E (J 173 D) D)) D) D) D) D) (E (J 189 D) D)) (E (J 193 D) D)) D) D) (E (J 207 D) D)) D) (E (J 217 D) D)) D) D) D) D) D) D) (E (J 275 D) D)) D) (E (J 301 D) D)) (E (J 317 D) D)) D) (E (J 359 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk481 : (State.search 14375 18744 101 3).Closed :=
  checkCertificate_sound cert_chunk481 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk482 : Certificate := (P (P (P (P (P (P (S (State.search 14375 18744 101 3) chunk481) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 169 D) D)) D) D) (E (J 175 D) D)) D) D) (E (J 183 D) D)) (E (J 187 D) D)) D) D) D) D) (E (J 205 D) D)) (E (J 209 D) D)) D) D) (E (J 225 D) D)) D) (E (J 237 D) D)) D) D) D) D) D) D) (E (J 309 D) D)) D) (E (J 343 D) D)) (E (J 365 D) D)) D) (E (J 419 D) D)) (E (J 457 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 185 D) D)) D) D) (E (J 193 D) D)) D) (E (J 199 D) D)) D) D) (E (J 209 D) D)) D) D) (E (J 221 D) D)) (E (J 225 D) D)) D) D) D) D) (E (J 253 D) D)) (E (J 259 D) D)) D) D) (E (J 283 D) D)) D) (E (J 305 D) D)) D) D) D) D) D) D) (E (J 431 D) D)) D) (E (J 501 D) D)) (E (J 547 D) D)) D) (E (J 683 D) D)) (E (J 785 D) D)) D) (E (J 1151 D) D)) D) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk482 : (State.search 14375 18744 89 3).Closed :=
  checkCertificate_sound cert_chunk482 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk483 : Certificate := (P (P (P (P (P (S (State.search 14375 18744 89 3) chunk482) D) D) (E (J 95 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 207 D) D)) (E (J 209 D) D)) D) D) (E (J 219 D) D)) D) D) (E (J 229 D) D)) D) (E (J 237 D) D)) D) D) (E (J 251 D) D)) D) D) (E (J 269 D) D)) (E (J 275 D) D)) D) D) D) D) (E (J 317 D) D)) (E (J 327 D) D)) D) D) (E (J 367 D) D)) D) (E (J 403 D) D)) D) D) D) D) D) D) (E (J 661 D) D)) D) (E (J 839 D) D)) (E (J 979 D) D)) D) (E (J 1513 D) D)) (E (J 2125 D) D)) D) (E (J 15089 D) D))) D)) D) (E (J 101 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 237 D) D)) (E (J 241 D) D)) D) D) (E (J 253 D) D)) D) D) (E (J 267 D) D)) D) (E (J 277 D) D)) D) D) (E (J 297 D) D)) D) D) (E (J 321 D) D)) (E (J 329 D) D)) D) D) D) D) (E (J 391 D) D)) (E (J 409 D) D)) D) D) (E (J 473 D) D)) D) (E (J 533 D) D)) D) D) D) D) D) D) (E (J 1099 D) D)) D) (E (J 1701 D) D)) (E (J 2393 D) D)) D) (E (J 17161 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk483 : (State.search 14375 18744 79 3).Closed :=
  checkCertificate_sound cert_chunk483 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk484 : Certificate := (P (P (P (P (S (State.search 14375 18744 79 3) chunk483) D) D) (E (J 113 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 283 D) D)) (E (J 287 D) D)) D) D) D) D) (E (J 313 D) D)) (E (J 319 D) D)) D) D) (E (J 341 D) D)) D) D) (E (J 367 D) D)) D) (E (J 387 D) D)) D) D) (E (J 427 D) D)) D) D) (E (J 477 D) D)) (E (J 499 D) D)) D) D) D) D) (E (J 655 D) D)) (E (J 703 D) D)) D) D) (E (J 919 D) D)) D) (E (J 1175 D) D)) D) D) D) D) D) D)) D)) (E (J 119 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 317 D) D)) (E (J 323 D) D)) D) D) D) D) (E (J 357 D) D)) (E (J 365 D) D)) D) D) (E (J 391 D) D)) D) D) (E (J 427 D) D)) D) (E (J 455 D) D)) D) D) (E (J 509 D) D)) D) D) (E (J 583 D) D)) (E (J 615 D) D)) D) D) D) D) (E (J 873 D) D)) (E (J 961 D) D)) D) D) (E (J 1411 D) D)) D) (E (J 2129 D) D)) D) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk484 : (State.search 14375 18744 71 3).Closed :=
  checkCertificate_sound cert_chunk484 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk485 : Certificate := (P (P (P (P (P (S (State.search 14375 18744 71 3) chunk484) D) (E (J 133 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 405 D) D)) (E (J 413 D) D)) D) (E (J 431 D) D)) (E (J 441 D) D)) D) D) D) D) (E (J 507 D) D)) (E (J 523 D) D)) D) D) (E (J 581 D) D)) D) D) (E (J 661 D) D)) D) (E (J 731 D) D)) D) D) (E (J 881 D) D)) D) D) (E (J 1131 D) D)) (E (J 1257 D) D)) D) D) D) D) (E (J 3171 D) D)) (E (J 4737 D) D)) D)) D)) D) D) (E (J 165 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 975 D) D)) (E (J 1025 D) D)) D) (E (J 1149 D) D)) (E (J 1225 D) D)) D) D) D) D) (E (J 1891 D) D)) (E (J 2139 D) D)) D) D) (E (J 3639 D) D)) D) D) (E (J 14645 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk485 : (State.search 14375 18744 61 3).Closed :=
  checkCertificate_sound cert_chunk485 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk486 : Certificate := (P (P (P (P (S (State.search 625 781 31 4) chunk474) (E (J 31 (P (P (P (P (S (State.search 18125 23430 41 3) chunk479) D) (E (J 231 D) (E (J 279 D) D))) D) D)) (E (J 33 (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) D) D) (E (J 89 D) D)) D) D) (E (J 113 D) D)) D) (E (J 145 D) D)) (E (J 173 D) D)) D) (E (J 317 D) D)) D)) D))) D) D) (E (J 43 (P (P (P (P (P (P (P (P (S (State.search 14375 18744 61 3) chunk485) (E (J 181 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 2085 D) D)) (E (J 2333 D) D)) D) (E (J 3087 D) D)) (E (J 3705 D) D)) D) D) D) D)) D)) D) D) (E (J 275 D) (E (J 305 D) D))) D) D) (E (J 801 D) (E (J 1245 D) D))) D)) (E (J 47 (P (P (P (P (P (P (P (P (P (P D (E (J 175 D) D)) D) D) (E (J 235 D) D)) (E (J 271 D) D)) D) D) (E (J 555 D) D)) D) D)) (E (J 47 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk486 : (State.search 625 781 23 4).Closed :=
  checkCertificate_sound cert_chunk486 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk487 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D D) D) (E (J 1625 D) D)) D) D) D)) (E (P (P (P (P (P (P D D) D) (E (J 1897 D) D)) D) D) (E (J 3627 D) D)) D)) D) D) D) D) (E (J 155 (P (P (P (P (P D D) (E (J 3563 D) D)) D) D) (E (J 21021 D) D))) D)) (E (J 157 (P (P (P (P D D) (E (J 5671 D) D)) D) D)) D)) D) D) (E (J 167 (P D D)) D)) D) (E (J 173 D) D)) D) D) D) D) D) D) (E (J 209 D) D)) D) (E (J 225 D) D)) (E (J 233 D) D)) D) (E (J 255 D) D)) (E (J 267 D) D)) D) (E (J 301 D) D)) D) D) D) (E (J 417 D) D)) D) D) (E (J 627 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk487 : (State.search 11875 15620 83 3).Closed :=
  checkCertificate_sound cert_chunk487 _ (by decide +kernel)

end OddValuation17
