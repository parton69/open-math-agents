import OddHighExponent.Certificate045

namespace OddHighExponent
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk368 : Certificate := (P (P (P (P (P (P (S (State.search 4255 5472 53 3) chunk367) D) D) (E (J 65 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 133 D) D)) D) (E (J 137 D) D)) D) D) D) D) D) D) (E (J 159 D) D)) D) (E (J 167 D) D)) (E (J 173 D) D)) D) (E (J 185 D) D)) (E (J 191 D) D)) D) (E (J 207 D) D)) D) D) D) (E (J 255 D) D)) D) D) (E (J 321 D) D)) D) (E (J 399 D) D)) D) D) (E (J 679 D) D)) (E (J 915 D) D)) D) (E (J 3785 D) D))) (E (J 67 D) D))) D) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 153 D) D)) (E (J 155 D) D)) D) D) D) D) (E (J 167 D) D)) (E (J 169 D) D)) D) D) (E (J 181 D) D)) D) (E (J 189 D) D)) D) D) D) D) D) D) (E (J 231 D) D)) D) (E (J 249 D) D)) (E (J 259 D) D)) D) (E (J 287 D) D)) (E (J 303 D) D)) D) (E (J 345 D) D)) D) D) D) (E (J 507 D) D)) D) D) (E (J 857 D) D)) D) (E (J 1771 D) D)) D)) (E (J 77 D) D))) (E (J 81 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 169 D) D)) D) D) (E (J 175 D) D)) D) D) (E (J 183 D) D)) (E (J 187 D) D)) D) D) D) D) (E (J 205 D) D)) (E (J 209 D) D)) D) D) (E (J 225 D) D)) D) (E (J 239 D) D)) D) D) D) D) D) D) (E (J 309 D) D)) D) (E (J 345 D) D)) (E (J 365 D) D)) D) (E (J 421 D) D)) (E (J 457 D) D)) D) (E (J 561 D) D)) D) D) D) (E (J 1159 D) D)) D) D) (E (J 16973 D) D))) (E (J 85 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk368 : (State.search 4255 5472 41 3).Closed :=
  checkCertificate_sound cert_chunk368 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk369 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (P (P (P (P (P D D) (E (J 103 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (J 105 D) D)) (E (J 107 D) D)) D) (E (J 113 D) D)) D) D) D) (E (J 127 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 109 D) D)) D) (E (J 113 D) D)) (E (J 115 D) D)) D) (E (J 121 D) D)) D) D) D) (E (J 137 D) D)) D) D) (E (J 153 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 115 D) D)) D) (E (J 119 D) D)) (E (J 123 D) D)) D) (E (J 127 D) D)) (E (J 131 D) D)) D) (E (J 139 D) D)) D) D) D) (E (J 159 D) D)) D) D) (E (J 183 D) D)) D) (E (J 205 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 121 D) D)) D) (E (J 125 D) D)) (E (J 129 D) D)) D) (E (J 135 D) D)) (E (J 139 D) D)) D) (E (J 147 D) D)) D) D) D) (E (J 169 D) D)) D) D) (E (J 195 D) D)) D) (E (J 223 D) D)) D) D) (E (J 289 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 135 D) D)) D) (E (J 141 D) D)) (E (J 143 D) D)) D) (E (J 151 D) D)) (E (J 157 D) D)) D) (E (J 167 D) D)) D) D) D) (E (J 197 D) D)) D) D) (E (J 235 D) D)) D) (E (J 273 D) D)) D) D) (E (J 379 D) D)) (E (J 443 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk369 : (State.search 3565 4608 67 3).Closed :=
  checkCertificate_sound cert_chunk369 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk370 : Certificate := (P (P (P (P (P (P (P (S (State.search 3565 4608 67 3) chunk369) D) D) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 139 D) D)) D) (E (J 143 D) D)) D) D) D) D) D) D) (E (J 167 D) D)) D) (E (J 177 D) D)) (E (J 181 D) D)) D) (E (J 195 D) D)) (E (J 201 D) D)) D) (E (J 219 D) D)) D) D) D) (E (J 275 D) D)) D) D) (E (J 355 D) D)) D) (E (J 451 D) D)) D) D) (E (J 843 D) D)) (E (J 1241 D) D)) D)) D)) (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 141 D) D)) (E (J 143 D) D)) D) D) (E (J 151 D) D)) D) (E (J 155 D) D)) D) D) D) D) D) D) (E (J 183 D) D)) D) (E (J 195 D) D)) (E (J 201 D) D)) D) (E (J 217 D) D)) (E (J 227 D) D)) D) (E (J 251 D) D)) D) D) D) (E (J 325 D) D)) D) D) (E (J 441 D) D)) D) (E (J 599 D) D)) D) D) (E (J 1563 D) D)) (E (J 3863 D) D))) D)) D) D) (E (J 79 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 165 D) D)) D) D) (E (J 173 D) D)) (E (J 175 D) D)) D) D) D) D) (E (J 193 D) D)) (E (J 197 D) D)) D) D) (E (J 209 D) D)) D) (E (J 221 D) D)) D) D) D) D) D) D) (E (J 281 D) D)) D) (E (J 309 D) D)) (E (J 327 D) D)) D) (E (J 371 D) D)) (E (J 399 D) D)) D) (E (J 475 D) D)) D) D) D) (E (J 843 D) D)) D) D) (E (J 2605 D) D)) D)) (E (J 81 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk370 : (State.search 3565 4608 53 3).Closed :=
  checkCertificate_sound cert_chunk370 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk371 : Certificate := (P (P (P (P (P (S (State.search 3565 4608 53 3) chunk370) D) D) (E (J 99 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 201 D) D)) (E (J 203 D) D)) D) (E (J 207 D) D)) (E (J 209 D) D)) D) D) D) D) (E (J 223 D) D)) (E (J 225 D) D)) D) D) (E (J 235 D) D)) D) D) (E (J 247 D) D)) D) (E (J 257 D) D)) D) D) (E (J 273 D) D)) D) D) (E (J 293 D) D)) (E (J 301 D) D)) D) D) D) D) (E (J 353 D) D)) (E (J 367 D) D)) D) D) (E (J 417 D) D)) D) (E (J 463 D) D)) D) D) D) D) D) D) (E (J 841 D) D)) D) (E (J 1153 D) D)) (E (J 1435 D) D)) D) (E (J 2967 D) D)) (E (J 6825 D) D))) (E (J 103 D) D))) D) (E (J 123 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 255 D) D)) (E (J 257 D) D)) D) D) (E (J 265 D) D)) D) (E (J 269 D) D)) (E (J 273 D) D)) D) (E (J 279 D) D)) D) D) D) D) D) (E (J 299 D) D)) D) D) D) D) D) (E (J 327 D) D)) (E (J 333 D) D)) D) (E (J 345 D) D)) (E (J 351 D) D)) D) D) D) D) (E (J 391 D) D)) (E (J 401 D) D)) D) D) (E (J 435 D) D)) D) D) (E (J 477 D) D)) D) (E (J 513 D) D)) D) D) (E (J 583 D) D)) D) D) (E (J 683 D) D)) (E (J 727 D) D)) D) D) D) D) (E (J 1117 D) D)) (E (J 1265 D) D)) D) D) (E (J 2183 D) D)) D) (E (J 4555 D) D)) D)) (E (J 131 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk371 : (State.search 3565 4608 43 3).Closed :=
  checkCertificate_sound cert_chunk371 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk372 : Certificate := (E (P (P (P (P (P (S (State.search 3565 4608 43 3) chunk371) (E (J 143 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 325 D) D)) D) D) (E (J 335 D) D)) D) D) D) D) (E (J 355 D) D)) (E (J 359 D) D)) D) D) (E (J 373 D) D)) D) (E (J 385 D) D)) (E (J 391 D) D)) D) (E (J 403 D) D)) D) D) D) D) D) (E (J 449 D) D)) D) D) D) D) D) (E (J 515 D) D)) (E (J 529 D) D)) D) (E (J 559 D) D)) (E (J 577 D) D)) D) D) D) D) (E (J 691 D) D)) (E (J 723 D) D)) D) D) (E (J 839 D) D)) D) D) (E (J 1015 D) D)) D) (E (J 1193 D) D)) D) D) (E (J 1651 D) D)) D) D) (E (J 2825 D) D)) (E (J 3763 D) D)) D) D)) (E (J 155 D) D))) D) (E (J 227 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 1697 D) D)) D) D) (E (J 1997 D) D)) D) D) (E (J 2451 D) D)) D) D) D) D) (E (J 4111 D) D)) (E (J 4793 D) D)) D) D) (E (J 9871 D) D)) D) (E (J 37519 D) D))) (E (J 271 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (J 71 D) D)) (E (J 75 D) D)) D) D) (E (J 87 D) D)) D) D) (E (J 109 D) D)) D) (E (J 141 D) D)) (E (J 167 D) D)) D) (E (J 295 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk372 : (State.power 115 144 31 1 3).Closed :=
  checkCertificate_sound cert_chunk372 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk373 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D (E (J 107 D) D)) D)) D) (E (P (P (P (P D D) (E (J 111 D) D)) (E (J 113 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 115 D) D)) (E (J 119 D) D)) D) (E (J 123 D) D)) (E (J 127 D) D)) D) (E (J 133 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 123 D) D)) D) (E (J 127 D) D)) (E (J 131 D) D)) D) (E (J 137 D) D)) (E (J 141 D) D)) D) (E (J 149 D) D)) D) D) D) (E (J 173 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 133 D) D)) D) (E (J 139 D) D)) (E (J 141 D) D)) D) (E (J 149 D) D)) (E (J 155 D) D)) D) (E (J 165 D) D)) D) D) D) (E (J 193 D) D)) D) D) (E (J 229 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 133 D) D)) D) D) D) D) D) D) (E (J 153 D) D)) D) (E (J 161 D) D)) (E (J 167 D) D)) D) (E (J 177 D) D)) (E (J 183 D) D)) D) (E (J 199 D) D)) D) D) D) (E (J 243 D) D)) D) D) (E (J 301 D) D)) D) (E (J 367 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk373 : (State.search 3335 4320 73 3).Closed :=
  checkCertificate_sound cert_chunk373 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk374 : Certificate := (P (P (P (P (P (P (S (State.search 3335 4320 73 3) chunk373) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 137 D) D)) D) (E (J 141 D) D)) D) D) D) D) D) D) (E (J 163 D) D)) D) (E (J 173 D) D)) (E (J 177 D) D)) D) (E (J 189 D) D)) (E (J 197 D) D)) D) (E (J 215 D) D)) D) D) D) (E (J 267 D) D)) D) D) (E (J 339 D) D)) D) (E (J 427 D) D)) D) D) (E (J 765 D) D)) D)) D) (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 145 D) D)) (E (J 147 D) D)) D) D) (E (J 153 D) D)) D) (E (J 159 D) D)) D) D) D) D) D) D) (E (J 189 D) D)) D) (E (J 201 D) D)) (E (J 209 D) D)) D) (E (J 225 D) D)) (E (J 235 D) D)) D) (E (J 261 D) D)) D) D) D) (E (J 343 D) D)) D) D) (E (J 473 D) D)) D) (E (J 663 D) D)) D) D) (E (J 2089 D) D)) (E (J 10201 D) D))) D)) D) D) (E (J 77 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 159 D) D)) D) D) (E (J 165 D) D)) (E (J 167 D) D)) D) D) D) D) (E (J 183 D) D)) (E (J 185 D) D)) D) D) (E (J 199 D) D)) D) (E (J 209 D) D)) D) D) D) D) D) D) (E (J 261 D) D)) D) (E (J 285 D) D)) (E (J 299 D) D)) D) (E (J 335 D) D)) (E (J 359 D) D)) D) (E (J 419 D) D)) D) D) D) (E (J 681 D) D)) D) D) (E (J 1509 D) D)) D) (E (J 16653 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk374 : (State.search 3335 4320 61 3).Closed :=
  checkCertificate_sound cert_chunk374 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk375 : Certificate := (P (P (P (P (S (State.search 3335 4320 61 3) chunk374) (E (J 81 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 167 D) D)) D) D) (E (J 173 D) D)) D) D) (E (J 181 D) D)) (E (J 185 D) D)) D) D) D) D) (E (J 203 D) D)) (E (J 207 D) D)) D) D) (E (J 223 D) D)) D) (E (J 235 D) D)) D) D) D) D) D) D) (E (J 305 D) D)) D) (E (J 337 D) D)) (E (J 357 D) D)) D) (E (J 411 D) D)) (E (J 445 D) D)) D) (E (J 545 D) D)) D) D) D) (E (J 1087 D) D)) D) D) (E (J 8617 D) D))) D)) D) D) (E (J 97 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 197 D) D)) (E (J 201 D) D)) D) D) D) D) (E (J 213 D) D)) (E (J 215 D) D)) D) D) (E (J 225 D) D)) D) D) (E (J 235 D) D)) D) (E (J 243 D) D)) D) D) (E (J 259 D) D)) D) D) (E (J 277 D) D)) (E (J 283 D) D)) D) D) D) D) (E (J 329 D) D)) (E (J 341 D) D)) D) D) (E (J 383 D) D)) D) (E (J 423 D) D)) D) D) D) D) D) D) (E (J 715 D) D)) D) (E (J 929 D) D)) (E (J 1105 D) D)) D) (E (J 1833 D) D)) (E (J 2817 D) D)) D)) (E (J 99 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk375 : (State.search 3335 4320 53 3).Closed :=
  checkCertificate_sound cert_chunk375 _ (by decide +kernel)

end OddHighExponent
